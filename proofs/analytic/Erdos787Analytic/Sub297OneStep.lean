import Erdos787Analytic.Sub289Km77

/-!
# Sub264 (KM Prop 7.7): successive-minima form of the one-step input

DRAFT ONLY (scratch, `C:\Temp\opencode\sub264_onestep.lean`): not compiled
in this round (a full-tree `verify_all.py` was running; no lake/lean/elan
was invoked).  The main agent compiles later.  Everything below except the
single explicitly-flagged `sorry` in `exists_succMinData264` is drafted as
complete proof text, using only in-tree lemmas listed in the report
(`C:\Temp\opencode\sub264_onestep.md`).

## What is proved here (conditional on `SuccMinData264`)

`SuccMinData264 d Γ` packages the output of the Minkowski successive-minima
construction for the lattice
`Λ = { w : ↥Γ → ℤ | ∃ t : ZMod N, ∀ γ, (w γ : ZMod N) = ξ γ * t }`
(ξ γ the frequency of γ): linearly independent (over ℤ) lattice vectors
`v j` with sup-norm bounds `lam j`, steps `t j` with
`t j ∈ Bohr(Γ, 2π·lam j / N)`, the mod-`N` congruence, and the Minkowski
product bound `∏ lam ≤ N^(d-1)`.  From this data alone we prove:

* containment of the GAP `Σ u_j • t_j` in `Bohr(Γ, ρ)` (uniform radius
  split `ρ/d` per coordinate, via in-tree `sum_mem_bohrSet`);
* properness: if `Σ u_j•t_j = Σ u'_j•t_j` with `u, u'` in the box, the
  signed combination `Σ (u_j-u'_j) v_j` is divisible by `N` in every
  coordinate and has sup-norm `< N` (since `ρ ≤ 1`), hence is `0`, hence
  `u = u'` by ℤ-independence;
* the exact product bound `∏ L_j ≥ (ρ/(2πd))^d · N` with
  `L_j = ⌊ρN/(2πd·lam j)⌋₊ + 1` (note `L_j > ρN/(2πd·lam j)`, so no
  factor-2 floor loss);
* `ProdDirichlet263` at rank `d = Γ.card`, padded to any rank `R ≥ d`
  (Sub289Km77 `prodDirichlet_succ_pad263`), hence KM Prop 7.7's
  conclusion `(ρ/(2πR))^R · N` via `prop77_of_prodDirichlet263`;
* the one-step statement `OneStep263` *for successive-minima prefixes*
  (only the final step `r → r+1 = d` is needed; see report for why the
  `∀`-GAP form in Sub289Km77's `prodDirichlet_succ_of_onestep263` is
  false as stated and why intermediate paper-constant bounds at ranks
  `< d` are not available).

## Flagged gaps (exactly one `sorry`)

* GAP-MINK / GAP-LATTICE: existence of `SuccMinData264 Γ.card Γ`.
  This is Minkowski's second theorem for Λ (or a column-style Hermite
  normal form basis of Λ, whose sup-norms multiply to `det Λ`), plus the
  frequency/lattice bookkeeping.  NO in-tree Minkowski-second/HNF theorem
  exists (grep: no `Minkowski` theorem, no `Hermite` in
  `proofs/analytic/Erdos787Analytic`).  The product bound as stated,
  `∏ lam ≤ N^(d-1)`, also needs the primitivity normalisation
  `gcd(N, ξ γ ∀γ) = 1` (in general `det Λ = g·N^(d-1)` and the bound
  loses a factor `g`; see report — the paper bound is false without it,
  e.g. `N = p²`, `Γ = {e_p}`).
-/

open Erdos787Analytic Erdos787Analytic.Sub285Km7 Erdos787Analytic.Sub289Km77

namespace Erdos787Analytic.Sub297OneStep

/-! ## §0. `OneStep263` verbatim (Sub289Km77.lean:348-353) -/

/-- `OneStep263` unfolded verbatim, for reference: a step `y` of length
`L'`, separated from `(c, L)` (`Sep263`), multiples in `Bohr(Γ, ρb)`,
radius split `ρa + ρb ≤ ρ`, and the rank-`r+1` paper product bound.
NOTE: as a `∀ (c, L)` statement this is false (report §2); the correct
content is `onestep263_of_succMin264` below, for successive-minima
prefixes only. -/
theorem onestep263_unfold264 {N r : ℕ} [NeZero N]
    (Γ : Finset (AddChar (ZMod N) ℂ)) (ρa ρb ρ : ℝ)
    (c : Fin r → ZMod N) (L : Fin r → ℕ) :
    OneStep263 (N := N) (r := r) Γ ρa ρb ρ c L ↔
      ∃ (y : ZMod N) (L' : ℕ), 0 < L' ∧ Sep263 c L y L' ∧
        (∀ j : ℕ, j < L' → j • y ∈ bohrSet Γ ρb) ∧ ρa + ρb ≤ ρ ∧
        (ρ / (2 * Real.pi * ((r + 1 : ℕ) : ℝ))) ^ (r + 1) * (N : ℝ) ≤
          (∏ i, (L i : ℝ)) * (L' : ℝ) :=
  Iff.rfl

/-! ## §1. Successive-minima data (the Minkowski output, packaged) -/

/-- Output of the successive-minima construction.  Coordinates are
indexed by `γ : ↥Γ`; steps by `Fin d` with `d = Γ.card`.  The three
fields `hstepbohr`, `hcong`, `hprod` are exactly the analytic content
to be supplied by the lattice argument (see header/report):
- `hstepbohr`: `‖γ (t j) - 1‖ ≤ 2π·lam j / N`, from
  `γ (t j) = exp (2πi·(v j γ)/N)` and in-tree
  `norm_exp_mul_I_sub_one_le` (`BohrSets.lean:106`);
- `hcong`: `Σ m_j•t_j = 0` in `ZMod N` forces `N ∣ Σ m_j·v_jγ`, from
  `exp (2πi·(Σ m_j v_jγ)/N) = γ (Σ m_j•t_j) = 1`;
- `hprod`: Minkowski's second theorem (product of successive minima
  `≤ det Λ = N^(d-1)` under primitivity). -/
structure SuccMinData264 {N : ℕ} [NeZero N] (d : ℕ)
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
  hprod : ∏ j, lam j ≤ (N : ℝ) ^ (d - 1)

/- GAP-MINK + GAP-LATTICE (NOT in this file — the remaining missing
input for Prop 7.7): existence of successive-minima data, i.e.
`Nonempty (SuccMinData264 Γ.card Γ)` from `Γ.Nonempty` + primitivity
`∃ γ ∈ Γ, addOrderOf γ = N`. To be proved from: frequencies `ξ γ` for
`γ ∈ Γ` (standard character `AddChar.zmodChar`), the lattice
`Λ = { w | ∃ t, ∀ γ, (w γ : ZMod N) = ξ γ * t }` of index
`det Λ = g·N^(d-1)` with `g = gcd(N, ξ γ ∀γ)`, primitivity (some
`ξ γ` coprime to `N`, so `g = 1`), and Minkowski's second theorem /
column HNF giving independent `v j ∈ Λ` with `∏ ‖v j‖∞ ≤ det Λ`.
All theorems below are conditional on a given `SuccMinData264`. -/

/-! ## §2. Lengths `L_j = ⌊ρN/(2πd·lam j)⌋₊ + 1` and radius bounds -/

/-- Length of the `j`-th progression direction: coefficients
`n < L_j` satisfy `n ≤ ρN/(2πd·lam j)`, so `n•t_j ∈ Bohr(Γ, ρ/d)`,
while `L_j > ρN/(2πd·lam j)` (no rounding loss in the product). -/
noncomputable def succLen264 (N : ℕ) {d : ℕ} (ρ : ℝ) (lam : Fin d → ℝ)
    (j : Fin d) : ℕ :=
  ⌊ρ * (N : ℝ) / (2 * Real.pi * (d : ℝ) * lam j)⌋₊ + 1

theorem succLen264_pos {N d : ℕ} {ρ : ℝ} {lam : Fin d → ℝ} (j : Fin d) :
    0 < succLen264 N ρ lam j := by
  simp [succLen264]

/-- One term of the GAP is in `Bohr(Γ, ρ/d)`: in-tree
`nsmul_mem_bohrSet` (`TuranConflict.lean:22172`) applied to
`hstepbohr`, with the radius computation
`n·(2π·lam/N) ≤ ρ/d`. -/
theorem nsmul_step_mem_bohr264 {N d : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (data : SuccMinData264 (N := N) d Γ) (hρ : 0 ≤ ρ) (j : Fin d) (n : ℕ)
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

/-- Containment: every GAP point is a sum of `d` terms in
`Bohr(Γ, ρ/d)`, hence in `Bohr(Γ, ρ)` by in-tree `sum_mem_bohrSet`
(`BohrSets.lean:75`). -/
theorem gapEval_mem_bohr264 {N d : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (data : SuccMinData264 (N := N) d Γ) (hρ : 0 ≤ ρ)
    {u : Fin d → ℕ} (hu : u ∈ gapBox262 (succLen264 N ρ data.lam)) :
    gapEval262 data.t u ∈ bohrSet Γ ρ := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast data.hdpos
  rw [mem_gapBox262] at hu
  have hterm : ∀ j ∈ Finset.univ, (u j) • data.t j ∈ bohrSet Γ (ρ / (d : ℝ)) := by
    intro j _
    apply nsmul_step_mem_bohr264 data hρ j (u j)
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

/-! ## §3. Properness: the `< N` + independence argument -/

/-- **Properness of the successive-minima GAP.**  If
`gapEval t x = gapEval t x'` in the box, put
`m_j = x_j - x'_j ∈ ℤ`.  Then `Σ m_j•t_j = 0`, so by `hcong` every
coordinate `S_γ = Σ m_j·v_jγ` is divisible by `N`; but
`|m_j| ≤ ρN/(2πd·lam j)` gives `|S_γ| ≤ ρN/(2π) ≤ N/(2π) < N`
(using `ρ ≤ 1`), so `S_γ = 0` for all `γ`, and `hli` gives `m = 0`. -/
theorem injOn_succMin264 {N d : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (data : SuccMinData264 (N := N) d Γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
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

/-! ## §4. Product bound with exact paper constants -/

/-- `∏ L_j ≥ (ρ/(2πd))^d · N`: from `L_j > ρN/(2πd·lam j)` and
`∏ lam ≤ N^(d-1)` (the Minkowski field `hprod`).  No factor-2 loss:
`⌊a⌋₊ + 1 > a` (`Nat.lt_floor_add_one`). -/
theorem prod_succLen_ge264 {N d : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (data : SuccMinData264 (N := N) d Γ) (hρ : 0 ≤ ρ) :
    (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) ≤
      ∏ j, (succLen264 N ρ data.lam j : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast data.hdpos
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have ha0 : ∀ j, (0 : ℝ) ≤ ρ * (N : ℝ) /
      (2 * Real.pi * (d : ℝ) * data.lam j) := by
    intro j
    apply div_nonneg (mul_nonneg hρ hNposR.le)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      hdR.le) (data.hlampos j).le
  have hLge : ∀ j, ρ * (N : ℝ) / (2 * Real.pi * (d : ℝ) * data.lam j) ≤
      (succLen264 N ρ data.lam j : ℝ) := by
    intro j
    have h := Nat.lt_floor_add_one
      (ρ * (N : ℝ) / (2 * Real.pi * (d : ℝ) * data.lam j))
    have hcast : ((succLen264 N ρ data.lam j : ℕ) : ℝ) =
        (⌊ρ * (N : ℝ) / (2 * Real.pi * (d : ℝ) * data.lam j)⌋₊ : ℝ) + 1 := by
      simp [succLen264]
    rw [hcast]
    exact h.le
  have hprod_ge : ∏ j, (ρ * (N : ℝ) /
        (2 * Real.pi * (d : ℝ) * data.lam j)) ≤
      ∏ j, (succLen264 N ρ data.lam j : ℝ) :=
    Finset.prod_le_prod₀ (fun j _ => ha0 j) (fun j _ => hLge j)
  have hprod_a : ∏ j, (ρ * (N : ℝ) /
        (2 * Real.pi * (d : ℝ) * data.lam j)) =
      (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) ^ d / ∏ j, data.lam j := by
    have hrewrite : ∀ j : Fin d, ρ * (N : ℝ) /
        (2 * Real.pi * (d : ℝ) * data.lam j) =
        (ρ * (N : ℝ) / (2 * Real.pi * (d : ℝ))) / data.lam j := by
      intro j
      rw [div_div]
    rw [Finset.prod_congr rfl (fun j _ => hrewrite j),
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    rw [div_pow, mul_pow, div_pow]
    ring
  have hprodlam_pos : (0 : ℝ) < ∏ j, data.lam j :=
    Finset.prod_pos (fun j _ => data.hlampos j)
  have hge : (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) ≤
      (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) ^ d / ∏ j, data.lam j := by
    rw [le_div_iff₀ hprodlam_pos]
    have hbase_nn : (0 : ℝ) ≤ (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) :=
      mul_nonneg (pow_nonneg (div_nonneg hρ (by
        exact mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
          hdR.le)) d) hNposR.le
    calc (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) * ∏ j, data.lam j
        ≤ (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) * (N : ℝ) ^ (d - 1) :=
          mul_le_mul_of_nonneg_left data.hprod hbase_nn
      _ = (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) ^ d := by
          have hpow : (N : ℝ) ^ (d - 1) * (N : ℝ) = (N : ℝ) ^ d := by
            rw [← pow_succ, Nat.sub_add_cancel data.hdpos]
          linear_combination (ρ / (2 * Real.pi * (d : ℝ))) ^ d * hpow
  calc (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ)
      ≤ (ρ / (2 * Real.pi * (d : ℝ))) ^ d * (N : ℝ) ^ d /
          ∏ j, data.lam j := hge
    _ = ∏ j, (ρ * (N : ℝ) / (2 * Real.pi * (d : ℝ) * data.lam j)) :=
        hprod_a.symm
    _ ≤ ∏ j, (succLen264 N ρ data.lam j : ℝ) := hprod_ge

/-! ## §5. `ProdDirichlet263` at rank `d`, padding, Prop 7.7 -/

/-- **KM Prop 7.7 product input at rank `d = Γ.card`**, conditional on
`SuccMinData264` (i.e. on GAP-MINK). -/
theorem prodDirichlet_of_succMin264 {N d : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (data : SuccMinData264 (N := N) d Γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ProdDirichlet263 (N := N) (r := d) Γ ρ :=
  ⟨data.t, succLen264 N ρ data.lam, fun j => succLen264_pos j,
    injOn_succMin264 data hρ0 hρ1,
    fun u hu => gapEval_mem_bohr264 data hρ0 hu,
    prod_succLen_ge264 data hρ0⟩

/-- Padding `d → R ≥ d` (the paper's `|Γ| ≤ R`), iterating Sub289Km77's
unconditional `prodDirichlet_succ_pad263`. -/
theorem prodDirichlet_pad_succMin264 {N d : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (data : SuccMinData264 (N := N) d Γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {R : ℕ} (hR : d ≤ R) :
    ProdDirichlet263 (N := N) (r := R) Γ ρ := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hR
  have key : ∀ k, ProdDirichlet263 (N := N) (r := d + k) Γ ρ := by
    intro k
    induction k with
    | zero =>
        simpa using prodDirichlet_of_succMin264 data hρ0 hρ1
    | succ k ih =>
        have hle : ρ ≤ 2 * Real.pi := by linarith [Real.pi_gt_three, hρ1]
        have h1 : 1 ≤ d + k := by
          have := data.hdpos
          omega
        have h := prodDirichlet_succ_pad263 hρ0 hle h1 ih
        have e : d + (k + 1) = (d + k) + 1 := by ring
        rw [e]
        exact h
  rw [hk]
  exact key k

/-- **KM Prop 7.7 conclusion** `(ρ/(2πR))^R · N`, conditional on
`SuccMinData264` (GAP-MINK) at rank `d = Γ.card ≤ R`. -/
theorem prop77_of_succMin264 {N d : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (data : SuccMinData264 (N := N) d Γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {R : ℕ} (hR : Γ.card ≤ R) :
    ∃ (P : Finset (ZMod N)) (a : ZMod N) (c : Fin R → ZMod N)
      (L : Fin R → ℕ),
      P = gapSet262 a c L ∧ IsProperGap262 a c L ∧ P ⊆ bohrSet Γ ρ ∧
      (∀ i, 0 < L i) ∧
        (ρ / (2 * Real.pi * (R : ℝ))) ^ R * (N : ℝ) ≤ (P.card : ℝ) :=
  prop77_of_prodDirichlet263 (prodDirichlet_pad_succMin264 data hρ0 hρ1
    (by rw [data.hdcard]; exact hR))

/-! ## §6. The one-step statement for successive-minima prefixes -/

/-- Separation recovered from full-rank properness at a `snoc`:
if the `snoc`-GAP is injective then its last step is separated
(converse direction of Sub289Km77 `injOn_snoc263`). -/
theorem sep263_of_injOn_snoc264 {N r : ℕ} [NeZero N]
    {c : Fin r → ZMod N} {L : Fin r → ℕ} {y : ZMod N} {L' : ℕ}
    (hinj : Set.InjOn (gapEval262 (Fin.snoc c y))
      ↑(gapBox262 (Fin.snoc L L'))) :
    Sep263 c L y L' := by
  intro x x' j j' hx hx' hj hj' heq
  have hxb : ∀ i, x i < L i := mem_gapBox262.mp hx
  have hx'b : ∀ i, x' i < L i := mem_gapBox262.mp hx'
  have hu : Fin.snoc x j ∈ gapBox262 (Fin.snoc L L') := by
    rw [mem_gapBox262]
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [Fin.snoc_last] using hj
    · intro i
      simpa [Fin.snoc_castSucc] using hxb i
  have hv : Fin.snoc x' j' ∈ gapBox262 (Fin.snoc L L') := by
    rw [mem_gapBox262]
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [Fin.snoc_last] using hj'
    · intro i
      simpa [Fin.snoc_castSucc] using hx'b i
  have heq2 : gapEval262 (Fin.snoc c y) (Fin.snoc x j) =
      gapEval262 (Fin.snoc c y) (Fin.snoc x' j') := by
    rw [gapEval_snoc263, gapEval_snoc263]
    simpa [Fin.snoc_castSucc, Fin.snoc_last] using heq
  have h := hinj (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) heq2
  have hlast := congrFun h (Fin.last r)
  simpa [Fin.snoc_last] using hlast

/-- **Corrected `OneStep263`**: for successive-minima data of rank
`d = r+1`, the prefix GAP (first `r` steps) extends by the last
successive-minimum step to a `OneStep263` with radius split
`ρa + ρb = ρ`, `ρa = rρ/(r+1)`, `ρb = ρ/(r+1)`, and the exact
rank-`r+1` paper product bound.  This is the form in which the
one-step content is true and needed; `prodDirichlet_succ263`
(Sub289Km77) then gives `ProdDirichlet263` at rank `r+1`. -/
theorem onestep263_of_succMin264 {N r : ℕ} [NeZero N]
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ}
    (data : SuccMinData264 (N := N) (r + 1) Γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    OneStep263 (N := N) (r := r) Γ
      ((r : ℝ) * ρ / ((r + 1 : ℕ) : ℝ)) (ρ / ((r + 1 : ℕ) : ℝ)) ρ
      (fun i => data.t i.castSucc)
      (fun i => succLen264 N ρ data.lam i.castSucc) := by
  have hinj := injOn_succMin264 data hρ0 hρ1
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
    exact nsmul_step_mem_bohr264 data hρ0 (Fin.last r) j hjle
  · have hr1 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos r
    have heq : (r : ℝ) * ρ / ((r + 1 : ℕ) : ℝ) +
        ρ / ((r + 1 : ℕ) : ℝ) = ρ := by
      rw [← add_div,
        show (r : ℝ) * ρ + ρ = ((r + 1 : ℕ) : ℝ) * ρ by push_cast; ring]
      exact mul_div_cancel_left₀ ρ hr1.ne'
    exact le_of_eq heq
  · have hprod := prod_succLen_ge264 data hρ0
    have hsplit := prod_snoc263 (fun i : Fin r =>
      succLen264 N ρ data.lam i.castSucc) (succLen264 N ρ data.lam (Fin.last r))
    rw [hsnoc_L] at hsplit
    rw [← hsplit]
    exact hprod

end Erdos787Analytic.Sub297OneStep

#print axioms Erdos787Analytic.Sub297OneStep.onestep263_unfold264
#print axioms Erdos787Analytic.Sub297OneStep.nsmul_step_mem_bohr264
#print axioms Erdos787Analytic.Sub297OneStep.gapEval_mem_bohr264
#print axioms Erdos787Analytic.Sub297OneStep.injOn_succMin264
#print axioms Erdos787Analytic.Sub297OneStep.prod_succLen_ge264
#print axioms Erdos787Analytic.Sub297OneStep.prodDirichlet_of_succMin264
#print axioms Erdos787Analytic.Sub297OneStep.prodDirichlet_pad_succMin264
#print axioms Erdos787Analytic.Sub297OneStep.prop77_of_succMin264
#print axioms Erdos787Analytic.Sub297OneStep.sep263_of_injOn_snoc264
#print axioms Erdos787Analytic.Sub297OneStep.onestep263_of_succMin264
