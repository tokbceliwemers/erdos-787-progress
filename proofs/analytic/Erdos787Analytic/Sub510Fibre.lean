import Erdos787Analytic.Sub507Uniform
import Erdos787Analytic.Sub504Equi

/-!
# Sub487 — fibre density (i′): pointwise is false; the averaged form is
# exactly the span input of Sub507, and `DefectAvg486` alone is vacuous

Scratch only: `C:\Temp\opencode\sub487_fibre.lean` (+ `.md`). No edits to
`proofs/`. Verify from `proofs\analytic`:
`lake env lean C:\Temp\opencode\sub487_fibre.lean` (retry once). No sorry.
Namespace `Erdos787Analytic.Sub510Fibre`.

## Verdict

* **Pointwise (i′) is false in general** (§1, Lean-proved). On `ZMod 8` with
  `γ487 = fun _ => zmodChar 8 (-1)` (so `ker Φ = {0,2,4,6}`) and
  `S487 = {0,1,3,5,7}` (`α = 5/8`), the fibre over `0` meets `S487` but has
  density `1/4 < 5/16 = α/2` (`pointwise_fiber_lower_false487`). The same
  example kills the `∀V ⊆ S` averaged form for `S`
  (`avg_fiber_lower_S_false487`, `V = {0}`). Moreover
  `‖relCoeff264 S487 psi487‖ = 3/5 ≥ 1/2` (`norm_relCoeff_S487_psi487`), so
  the basis character itself lies in `Spec_{1/2}(S487)`; `{psi487}` is
  dissociated (`dissociated_singleton_psi487`). (Python check in the `.md`:
  all other frequencies have `|rel| = 1/5 < 1/2`, so
  `Spec_{1/2}(S487) = {0, psi487}` — even a genuine `Spec_{1/2}` basis does
  not give pointwise fibre lower bounds on the support.)
  At odd `N` the same obstruction transports to `2S`: `d_{2S}(2t) = d_S(t)`
  (halving is unique on fibres since `γᵢ(s-t)` is an `N`-th root of unity
  equal to `±1`, hence `1`; see `.md` §2), so a tiny `S`-fibre gives a tiny
  `2S`-fibre over a point of the form `a + a`, `a ∈ S`. The `m_t ≤ 2^d`
  phenomenon in the prompt does not occur at odd `N`: the `2^d` sign choices
  in `(S¹)^d` collapse because `Im Φ` has odd order.
* **`DefectAvg486` (Sub504) with Bohr `L` is vacuous at small scales**
  (§2, Lean-proved): for every `γ, A` there is `ρ > 0` with
  `Bohr(Γ,ρ) = ker Φ_γ` (`exists_bohrSet_eq_coordKer487`), and then the
  averaged defect is *exactly zero* (`avgDefect486_bohr_ker_eq_zero487`),
  i.e. `DefectAvg486 γ ρ A (Bohr ρ) 0` (`exists_defectAvg486_zero487`).
  So the sampler hypothesis as stated in Sub504 (whole-Bohr average,
  Bohr smoothing set) cannot imply any fibre-density lower bound: it holds
  with `epsp = 0` for every `A`. This is the same obstruction Sub504 §3
  records (`rel_{Bohr} = 0` out-of-span). Any derivation of (i′) from the
  sampler must use extra scale/density input on `ρ', ρ''` (e.g. `|Bohr|`
  large), not `DefectAvg486` alone.
* **Smoothed density = fibre-density average** (§3, Lean-proved):
  for a `ker Φ`-periodic `B'` (e.g. any Bohr set),
  `smooth487 B' A t = (1/|B'|) Σ_{y∈B'} fiberDens487Gen γ A (t+y)`
  (`smooth487_eq_avg487`, double counting), `smooth487 B' A` is
  `ker Φ`-constant for Bohr `B'` (`smooth487_bohr_add_ker487`, the real
  form of Sub504 `convExp_ind_bohr_add_ker486`), and
  `smooth487 (ker Φ) A = fiberDens A` (`smooth487_coordKer487`, `rfl`).
  Hence `F` is a fibre-wise moving average of the fibre densities; a lower
  bound on `F` at a fibre does **not** imply the same bound for the fibre
  density itself (the `ZMod 8` fibre has `F = 1/4` at `B' = ker`, but
  `F ≡ α` at `B' = univ`).
* **The averaged form is exactly what Sub507 needs** (§4, Lean-proved):
  `EquipAvg487 γ S α θ β` replaces `Equip486(i)` (pointwise, all `t`) by
  (i′)_avg: `∀V ⊆ S, β|V|² ≤ Σ_{a,b∈V} fiberDens486 γ (2S) (a+b)`, keeping
  (ii) verbatim. Then `uniformZModAvg487`: `∀V ⊆ S, |V|² ≤
  LamAvg487 α θ β N · pairSet241c S V` with
  `LamAvg487 = (β - α/4)⁻¹ + 16θN` (same proof as Sub507 §5, with the
  out-of-span bound reproved from (ii) alone as
  `norm_out_sq_le487`). At `(α,θ,α/2)` this is `2/α + 16θN ≤ Lam486`.
  Pointwise (i) implies (i′)_avg (`equipAvg_of_equip486`), strictly: the
  counterexample above satisfies the *conclusion* shape only through the
  `16θN` diagonal term, not through (i). Conversely
  `equipAvg_of_smooth_transfer487`: (i′)_avg with `β = α/2 - err` follows
  from the smoothed averaged bound `SmoothAvg487` for
  `F_{Bohr(ρ')}(2S)` plus an `L¹(V+V)` transfer bound `Transfer487` with
  error `err < α/4` (`fiberAvg_lower_of_smooth_transfer487`). The transfer
  is precisely the step that `DefectAvg486` does **not** provide (§2);
  `epsp` accounting is in the `.md` §5.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub56PairEnergyDirect
open Erdos787Analytic.Sub507Uniform
open Erdos787Analytic.Sub504Equi
open Erdos787Analytic.Sub287Km85
open Erdos787Analytic.Sub292Km85Dyadic
open scoped Pointwise
open Classical

namespace Erdos787Analytic.Sub510Fibre

set_option maxHeartbeats 1500000

/-! ## §1. Counterexample on `ZMod 8`: pointwise (i′) and averaged-for-`S` fail -/

/-- The order-two character `1 ↦ -1` on `ZMod 8`. -/
noncomputable def psi487 : AddChar (ZMod 8) ℂ :=
  AddChar.zmodChar 8 (show ((-1 : ℂ)) ^ 8 = 1 by norm_num)

theorem psi487_apply487 (a : ZMod 8) : psi487 a = (-1 : ℂ) ^ a.val :=
  AddChar.zmodChar_apply _ a

theorem zmod8_cases487 (a : ZMod 8) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by
  have h : ∀ a : ZMod 8,
      a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by decide
  exact h a

theorem psi487_eq_one_iff487 {a : ZMod 8} :
    psi487 a = 1 ↔ a = 0 ∨ a = 2 ∨ a = 4 ∨ a = 6 := by
  rcases zmod8_cases487 a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · constructor
    · intro _
      exact Or.inl rfl
    · intro _
      rw [psi487_apply487, show (0 : ZMod 8).val = 0 by decide]
      norm_num
  · constructor
    · intro h
      rw [psi487_apply487, show (1 : ZMod 8).val = 1 by decide, pow_one] at h
      rw [Complex.ext_iff] at h
      norm_num at h
    · intro h
      exact absurd h (by decide)
  · constructor
    · intro _
      exact Or.inr (Or.inl rfl)
    · intro _
      rw [psi487_apply487, show (2 : ZMod 8).val = 2 by decide]
      norm_num
  · constructor
    · intro h
      rw [psi487_apply487, show (3 : ZMod 8).val = 3 by decide] at h
      rw [Complex.ext_iff] at h
      norm_num at h
    · intro h
      exact absurd h (by decide)
  · constructor
    · intro _
      exact Or.inr (Or.inr (Or.inl rfl))
    · intro _
      rw [psi487_apply487, show (4 : ZMod 8).val = 4 by decide]
      norm_num
  · constructor
    · intro h
      rw [psi487_apply487, show (5 : ZMod 8).val = 5 by decide] at h
      rw [Complex.ext_iff] at h
      norm_num at h
    · intro h
      exact absurd h (by decide)
  · constructor
    · intro _
      exact Or.inr (Or.inr (Or.inr rfl))
    · intro _
      rw [psi487_apply487, show (6 : ZMod 8).val = 6 by decide]
      norm_num
  · constructor
    · intro h
      rw [psi487_apply487, show (7 : ZMod 8).val = 7 by decide] at h
      rw [Complex.ext_iff] at h
      norm_num at h
    · intro h
      exact absurd h (by decide)

theorem psi487_zero487 : psi487 0 = 1 := by
  rw [psi487_apply487, show (0 : ZMod 8).val = 0 by decide]
  norm_num

theorem psi487_one487 : psi487 1 = -1 := by
  rw [psi487_apply487, show (1 : ZMod 8).val = 1 by decide]
  norm_num

theorem psi487_three487 : psi487 3 = -1 := by
  rw [psi487_apply487, show (3 : ZMod 8).val = 3 by decide]
  norm_num

theorem psi487_five487 : psi487 5 = -1 := by
  rw [psi487_apply487, show (5 : ZMod 8).val = 5 by decide]
  norm_num

theorem psi487_seven487 : psi487 7 = -1 := by
  rw [psi487_apply487, show (7 : ZMod 8).val = 7 by decide]
  norm_num

theorem psi487_ne_zero487 : psi487 ≠ 0 := by
  intro h
  have h1 := congrArg (fun χ : AddChar (ZMod 8) ℂ => χ 1) h
  rw [psi487_one487] at h1
  simp only [AddChar.zero_apply] at h1
  rw [Complex.ext_iff] at h1
  norm_num at h1

/-- The one-character family `γ487`. -/
noncomputable def gamma487 : Fin 1 → AddChar (ZMod 8) ℂ := fun _ => psi487

theorem coordKer487_eq : coordKer gamma487 = {0, 2, 4, 6} := by
  ext a
  simp only [mem_coordKer, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    exact psi487_eq_one_iff487.mp (h 0)
  · intro h i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact psi487_eq_one_iff487.mpr h

/-- The counterexample set: one point in the even fibre, all of the odd fibre. -/
def S487 : Finset (ZMod 8) := {0, 1, 3, 5, 7}

theorem S487_card487 : S487.card = 5 := by decide

theorem S487_nonempty487 : S487.Nonempty := ⟨0, by decide⟩

/-- **Fibre density at the tiny fibre**: `fiberDens486 γ487 S487 0 = 1/4`,
while `α = |S487|/8 = 5/8`, so `1/4 < α/2 = 5/16`. -/
theorem fiberDens487_at_zero :
    fiberDens486 gamma487 S487 0 = 1 / 4 := by
  unfold fiberDens486
  rw [coordKer487_eq]
  have hfil : (({0, 2, 4, 6} : Finset (ZMod 8)).filter
      (fun h => 0 + h ∈ S487)) = {0} := by decide
  rw [hfil]
  norm_num [show (({0, 2, 4, 6} : Finset (ZMod 8)).card) = 4 by decide,
    show (({0} : Finset (ZMod 8)).card) = 1 by decide]

/-- The basis character is in the `1/2`-large spectrum:
`‖relCoeff264 S487 psi487‖ = 3/5 ≥ 1/2`. -/
theorem norm_relCoeff_S487_psi487 :
    ‖relCoeff264 S487 psi487‖ = 3 / 5 := by
  rw [relCoeff264_apply442 S487_nonempty487]
  have hsum : (∑ x ∈ S487, (starRingEnd ℂ) (psi487 x)) = (-3 : ℂ) := by
    unfold S487
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [psi487_zero487, psi487_one487, psi487_three487,
      psi487_five487, psi487_seven487, map_one, map_neg]
    norm_num
  rw [hsum, S487_card487]
  have hcast : ((5 : ℕ) : ℂ)⁻¹ * (-3 : ℂ) = ((-3 / 5 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  norm_num

theorem dissociated_singleton_psi487 : DissociatedSet {psi487} := by
  intro P hP Q hQ hsum
  have hP' : P = ∅ ∨ P = {psi487} :=
    Finset.subset_singleton_iff.mp (Finset.mem_powerset.mp hP)
  have hQ' : Q = ∅ ∨ Q = {psi487} :=
    Finset.subset_singleton_iff.mp (Finset.mem_powerset.mp hQ)
  rcases hP' with rfl | rfl <;> rcases hQ' with rfl | rfl
  · rfl
  · exfalso
    simp only [Finset.sum_empty, Finset.sum_singleton] at hsum
    exact psi487_ne_zero487 hsum.symm
  · exfalso
    simp only [Finset.sum_empty, Finset.sum_singleton] at hsum
    exact psi487_ne_zero487 hsum
  · rfl

/-- **Pointwise (i′) is false on the support**: there is no universal implication
from density `α` (plus `t` in a fibre meeting `S`) to `α/2 ≤ dens_S(fibre t)`. -/
theorem pointwise_fiber_lower_false487 :
    ¬ ∀ (γ : Fin 1 → AddChar (ZMod 8) ℂ) (S : Finset (ZMod 8)) (α : ℝ),
      S.Nonempty → ((S.card : ℝ) / (8 : ℝ)) = α → 0 < α →
      ∀ t : ZMod 8, (∃ s ∈ S, coordMap γ s = coordMap γ t) →
        α / 2 ≤ fiberDens486 γ S t := by
  intro h
  have hle := h gamma487 S487 (5 / 8) S487_nonempty487
    (by rw [S487_card487]; norm_num) (by norm_num) 0 ⟨0, by decide, rfl⟩
  rw [fiberDens487_at_zero] at hle
  norm_num at hle

/-- **Averaged-for-`S` (i′) is also false for all `V ⊆ S`**: already
`V = {0}` violates it. The averaged form needed by Sub507 is for `2S`
with the *large-`V`* usage (§4), not this raw `∀V` statement for `S`. -/
theorem avg_fiber_lower_S_false487 :
    ¬ ∀ (γ : Fin 1 → AddChar (ZMod 8) ℂ) (S : Finset (ZMod 8)) (α : ℝ),
      S.Nonempty → ((S.card : ℝ) / (8 : ℝ)) = α → 0 < α →
      ∀ V ⊆ S, α / 2 * (V.card : ℝ) ^ 2 ≤
        ∑ a ∈ V, ∑ b ∈ V, fiberDens486 γ S (a + b) := by
  intro h
  have hle := h gamma487 S487 (5 / 8) S487_nonempty487
    (by rw [S487_card487]; norm_num) (by norm_num)
    {0} (Finset.singleton_subset_iff.mpr (by decide))
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one,
    one_pow, mul_one, add_zero] at hle
  rw [fiberDens487_at_zero] at hle
  norm_num at hle

/-! ## §2. Small-scale Bohr sets: `Bohr(Γ,ρ) = ker Φ` and `DefectAvg486` vacuity -/

/-- **Small Bohr sets collapse to the kernel**: on any finite abelian group,
for some `ρ > 0`, `Bohr(Γ,ρ) = ker Φ_γ` (as finsets). Proof: separate the
finitely many `t ∉ ker Φ` by the sum `s t = Σᵢ ‖γᵢ t - 1‖ > 0`. -/
theorem exists_bohrSet_eq_coordKer487 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {r : ℕ} (γ : Fin r → AddChar G ℂ) :
    ∃ ρ : ℝ, 0 < ρ ∧
      bohrSet (Finset.univ.image γ) ρ = coordKer γ := by
  classical
  by_cases hker : coordKer γ = Finset.univ
  · refine ⟨2, by norm_num, ?_⟩
    ext x
    rw [mem_bohrSet, hker]
    simp only [Finset.mem_univ, iff_true]
    intro ψ _
    calc ‖ψ x - 1‖ ≤ ‖ψ x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [AddChar.norm_apply]; norm_num
  · have hTne : (Finset.univ \ coordKer γ).Nonempty := by
      by_contra hcon
      apply hker
      have hempty : Finset.univ \ coordKer γ = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hcon
      apply Finset.eq_univ_of_forall
      intro x
      by_contra hx
      have hmem : x ∈ Finset.univ \ coordKer γ :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hempty] at hmem
      simp at hmem
    set s : G → ℝ := fun t => ∑ i, ‖γ i t - 1‖ with hsdef
    have hspos : ∀ t ∈ Finset.univ \ coordKer γ, 0 < s t := by
      intro t ht
      obtain ⟨_, htK⟩ := Finset.mem_sdiff.mp ht
      have hex : ∃ i, γ i t ≠ 1 := by
        by_contra hc
        push_neg at hc
        exact htK (mem_coordKer.mpr hc)
      obtain ⟨i, hi⟩ := hex
      have hterm : 0 < ‖γ i t - 1‖ := by
        rw [norm_pos_iff]
        exact sub_ne_zero.mpr hi
      calc (0 : ℝ) < ‖γ i t - 1‖ := hterm
        _ ≤ s t :=
          Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    have hDne : ((Finset.univ \ coordKer γ).image s).Nonempty := hTne.image s
    set m : ℝ := ((Finset.univ \ coordKer γ).image s).min' hDne with hmdef
    have hmpos : 0 < m := by
      have hminmem := Finset.min'_mem _ hDne
      obtain ⟨t0, ht0, ht0eq⟩ := Finset.mem_image.mp hminmem
      rw [hmdef, ← ht0eq]
      exact hspos t0 ht0
    have hden : (0 : ℝ) < 2 * ((r : ℝ) + 1) := by positivity
    have hρpos : (0 : ℝ) < m / (2 * ((r : ℝ) + 1)) := div_pos hmpos hden
    refine ⟨m / (2 * ((r : ℝ) + 1)), hρpos, ?_⟩
    ext x
    rw [mem_bohrSet, mem_coordKer]
    constructor
    · intro hx
      by_contra hxK
      have hxT : x ∈ Finset.univ \ coordKer γ :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
          fun hmem => hxK (mem_coordKer.mp hmem)⟩
      have hle1 : m ≤ s x :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x, hxT, rfl⟩)
      have hle2 : s x ≤ (r : ℝ) * (m / (2 * ((r : ℝ) + 1))) := by
        calc s x = ∑ i, ‖γ i x - 1‖ := rfl
          _ ≤ ∑ _i : Fin r, (m / (2 * ((r : ℝ) + 1))) :=
            Finset.sum_le_sum fun i _ =>
              hx (γ i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
          _ = (r : ℝ) * (m / (2 * ((r : ℝ) + 1))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      have hlt : (r : ℝ) * (m / (2 * ((r : ℝ) + 1))) < m := by
        have hfrac : (r : ℝ) / (2 * ((r : ℝ) + 1)) < 1 := by
          rw [div_lt_one hden]
          have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          linarith
        have heq : (r : ℝ) * (m / (2 * ((r : ℝ) + 1))) =
            m * ((r : ℝ) / (2 * ((r : ℝ) + 1))) := by ring
        rw [heq]
        calc m * ((r : ℝ) / (2 * ((r : ℝ) + 1))) < m * 1 :=
            mul_lt_mul_of_pos_left hfrac hmpos
          _ = m := mul_one m
      linarith [hle1, hle2, hlt]
    · intro hx ψ hψ
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hψ
      simp [hx i, hρpos.le]

/-- **Averaged defect at the collapsed scale is exactly zero**: if
`Bohr(Γ,ρ) = ker Φ_γ`, every shift in the average is a fibre shift, along
which `1_A * 1_{Bohr}` is constant (Sub504 `convExp_ind_bohr_add_ker486`). -/
theorem avgDefect486_bohr_ker_eq_zero487 {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρeq : bohrSet (Finset.univ.image γ) ρ = coordKer γ) (A : Finset G) :
    avgDefect486 A (bohrSet (Finset.univ.image γ) ρ)
      (bohrSet (Finset.univ.image γ) ρ) = 0 := by
  classical
  unfold avgDefect486
  have hsum0 : (∑ t ∈ bohrSet (Finset.univ.image γ) ρ,
      l2sq262 (fun x =>
        convExp (indFun263 A) (indFun263 (bohrSet (Finset.univ.image γ) ρ)) (x + t) -
          convExp (indFun263 A) (indFun263 (bohrSet (Finset.univ.image γ) ρ)) x)) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    rw [hρeq] at ht
    have hfun : (fun x =>
        convExp (indFun263 A) (indFun263 (bohrSet (Finset.univ.image γ) ρ)) (x + t) -
          convExp (indFun263 A) (indFun263 (bohrSet (Finset.univ.image γ) ρ)) x)
        = fun _ => 0 := by
      funext x
      rw [convExp_ind_bohr_add_ker486 ht x, sub_self]
    rw [hfun]
    simp [l2sq262]
  rw [hsum0]
  simp

/-- **`DefectAvg486` holds with `epsp = 0` for every `A, γ`** at a small
enough scale. Hence `DefectAvg486` alone (without scale/density input on
`ρ', ρ''`) implies no fibre-density lower bound whatsoever. -/
theorem exists_defectAvg486_zero487 {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {r : ℕ} (γ : Fin r → AddChar G ℂ) (A : Finset G) :
    ∃ ρ : ℝ, 0 < ρ ∧
      DefectAvg486 γ ρ A (bohrSet (Finset.univ.image γ) ρ) 0 := by
  classical
  obtain ⟨ρ, hρpos, hρeq⟩ := exists_bohrSet_eq_coordKer487 γ
  refine ⟨ρ, hρpos, ?_⟩
  unfold DefectAvg486
  rw [avgDefect486_bohr_ker_eq_zero487 hρeq A]
  norm_num

/-! ## §3. Smoothed density: fibre-density average, fibre-constancy -/

/-- Fibre density for a general finite abelian group (identical formula to
Sub507 `fiberDens486`, which is stated for `ZMod N`). -/
noncomputable def fiberDens487Gen {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {r : ℕ} (γ : Fin r → AddChar G ℂ) (A : Finset G) (t : G) : ℝ :=
  (((coordKer γ).filter (fun h => t + h ∈ A)).card : ℝ)
    / ((coordKer γ).card : ℝ)

theorem fiberDens487Gen_eq_486 {N r : ℕ} [NeZero N]
    (γ : Fin r → AddChar (ZMod N) ℂ) (A : Finset (ZMod N)) (t : ZMod N) :
    fiberDens487Gen γ A t = fiberDens486 γ A t := rfl

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {r : ℕ} {γ : Fin r → AddChar G ℂ}

theorem mem_coordKer_add487 {a b : G} (ha : a ∈ coordKer γ)
    (hb : b ∈ coordKer γ) : a + b ∈ coordKer γ :=
  mem_coordKer.mpr fun i => by
    rw [AddChar.map_add_eq_mul, mem_coordKer.mp ha i, mem_coordKer.mp hb i, mul_one]

theorem mem_coordKer_sub487 {a b : G} (ha : a ∈ coordKer γ)
    (hb : b ∈ coordKer γ) : a - b ∈ coordKer γ :=
  mem_coordKer.mpr fun i => by
    rw [AddChar.map_sub_eq_div, mem_coordKer.mp ha i, mem_coordKer.mp hb i, div_one]

/-- Fibre density depends only on the fibre: translating `t` by a kernel
element does not change it. -/
theorem fiberDens487Gen_add_ker487 {A : Finset G} {h : G} (hh : h ∈ coordKer γ)
    (t : G) :
    fiberDens487Gen γ A (t + h) = fiberDens487Gen γ A t := by
  classical
  unfold fiberDens487Gen
  have hcard : ((coordKer γ).filter (fun y => t + h + y ∈ A)).card =
      ((coordKer γ).filter (fun y => t + y ∈ A)).card := by
    refine Finset.card_bij (fun y _ => y + h) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨mem_coordKer_add487 hy.1 hh, ?_⟩
      have heq : t + (y + h) = t + h + y := by abel
      rw [heq]
      exact hy.2
    · intro a _ b _ hab
      exact add_right_cancel_iff.mp hab
    · intro z hz
      rw [Finset.mem_filter] at hz
      refine ⟨z - h, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨mem_coordKer_sub487 hz.1 hh, ?_⟩
      have heq : t + h + (z - h) = t + z := by abel
      rw [heq]
      exact hz.2
  rw [hcard]

/-- **Smoothed density** of `A` by a finset `B'` (real form of Sub504's
`convExp (indFun263 A) (indFun263 B')`, normalised by `|B'|`). -/
noncomputable def smooth487 (B' A : Finset G) (t : G) : ℝ :=
  (((B'.filter (fun y => t + y ∈ A)).card : ℝ) / ((B'.card : ℝ)))

/-- **Smoothing = averaging fibre densities**: for `ker Φ`-periodic `B'`,
`smooth487 B' A t` is the average of `fiberDens487Gen γ A` over the
`B'`-neighbourhood of the fibre of `t`. Double counting over
`B' × ker Φ` (translation by `h ∈ ker Φ` permutes `B'`). -/
theorem smooth487_eq_avg487 {B' : Finset G}
    (hper : ∀ (y h' : G), h' ∈ coordKer γ → (y + h' ∈ B' ↔ y ∈ B'))
    (hBne : B'.Nonempty) (A : Finset G) (t : G) :
    smooth487 B' A t =
      ((B'.card : ℝ))⁻¹ * ∑ y ∈ B', fiberDens487Gen γ A (t + y) := by
  classical
  have hKne : (coordKer γ).Nonempty :=
    ⟨0, mem_coordKer.mpr (fun i => (γ i).map_zero_eq_one)⟩
  have hKpos : (0 : ℝ) < ((coordKer γ).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hKne
  have himage : ∀ h ∈ coordKer γ, B'.image (fun y => y + h) = B' := by
    intro h hh
    ext z
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hper y h hh).mpr hy
    · intro hz
      exact ⟨z - h, (hper (z - h) h hh).mp (by simpa using hz), sub_add_cancel z h⟩
  have hkey : (∑ y ∈ B', fiberDens487Gen γ A (t + y)) =
      ((B'.filter (fun y => t + y ∈ A)).card : ℝ) := by
    have hstep : ∀ y : G, fiberDens487Gen γ A (t + y) =
        ((coordKer γ).card : ℝ)⁻¹ *
          ∑ h ∈ coordKer γ, (if t + y + h ∈ A then (1 : ℝ) else 0) := by
      intro y
      unfold fiberDens487Gen
      rw [← Finset.sum_boole, div_eq_mul_inv,
        mul_comm (∑ h ∈ coordKer γ, (if t + y + h ∈ A then (1 : ℝ) else 0))]
    calc (∑ y ∈ B', fiberDens487Gen γ A (t + y))
        = ∑ y ∈ B', ((coordKer γ).card : ℝ)⁻¹ *
            ∑ h ∈ coordKer γ, (if t + y + h ∈ A then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun y _ => hstep y
      _ = ((coordKer γ).card : ℝ)⁻¹ *
            ∑ y ∈ B', ∑ h ∈ coordKer γ,
              (if t + y + h ∈ A then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
      _ = ((coordKer γ).card : ℝ)⁻¹ *
            ∑ h ∈ coordKer γ, ∑ y ∈ B',
              (if t + y + h ∈ A then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
      _ = ((coordKer γ).card : ℝ)⁻¹ *
            ∑ h ∈ coordKer γ, ∑ y ∈ B',
              (if t + (y + h) ∈ A then (1 : ℝ) else 0) := by
          congr 1
          apply Finset.sum_congr rfl
          intro h _
          apply Finset.sum_congr rfl
          intro y _
          rw [add_assoc]
      _ = ((coordKer γ).card : ℝ)⁻¹ *
            ∑ h ∈ coordKer γ, ∑ z ∈ B',
              (if t + z ∈ A then (1 : ℝ) else 0) := by
          congr 1
          apply Finset.sum_congr rfl
          intro h hh
          have hsumimg : (∑ z ∈ B'.image (fun y : G => y + h),
                (if t + z ∈ A then (1 : ℝ) else 0)) =
              ∑ y ∈ B', (if t + (y + h) ∈ A then (1 : ℝ) else 0) :=
            Finset.sum_image
              (fun (a : G) _ (b : G) _ hab => add_right_cancel hab)
          conv_rhs => rw [← himage h hh]
          exact hsumimg.symm
      _ = ((coordKer γ).card : ℝ)⁻¹ *
            (((coordKer γ).card : ℝ) *
              ((B'.filter (fun y => t + y ∈ A)).card : ℝ)) := by
          congr 1
          rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_boole]
      _ = ((B'.filter (fun y => t + y ∈ A)).card : ℝ) := by
          rw [← mul_assoc, inv_mul_cancel₀ hKpos.ne', one_mul]
  unfold smooth487
  rw [← hkey]
  exact (div_eq_mul_inv _ _).trans (mul_comm _ _)

/-- Smoothing by the kernel itself is the fibre density. -/
theorem smooth487_coordKer487 (A : Finset G) (t : G) :
    smooth487 (coordKer γ) A t = fiberDens487Gen γ A t := rfl

/-- **Bohr smoothing is fibre-constant** (real form of Sub504
`convExp_ind_bohr_add_ker486`): from `smooth487_eq_avg487` and
fibre-constancy of the fibre density. -/
theorem smooth487_bohr_add_ker487 {ρ' : ℝ} (hρ' : 0 ≤ ρ') (A : Finset G)
    {h : G} (hh : h ∈ coordKer γ) (t : G) :
    smooth487 (bohrSet (Finset.univ.image γ) ρ') A (t + h) =
      smooth487 (bohrSet (Finset.univ.image γ) ρ') A t := by
  classical
  have hBne : (bohrSet (Finset.univ.image γ) ρ').Nonempty :=
    ⟨0, zero_mem_bohrSet hρ'⟩
  have hper : ∀ (y h' : G), h' ∈ coordKer γ →
      (y + h' ∈ bohrSet (Finset.univ.image γ) ρ' ↔
        y ∈ bohrSet (Finset.univ.image γ) ρ') :=
    fun y h' hh' => bohrSet_add_mem_iff486 hh'
  rw [smooth487_eq_avg487 hper hBne, smooth487_eq_avg487 hper hBne]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  have heq : t + h + y = (t + y) + h := by abel
  rw [heq, fiberDens487Gen_add_ker487 hh]

/-! ## §4. Averaged (i′): `EquipAvg487` ⇒ uniform bound (Sub507 with (i) replaced) -/

/-- **Averaged fibre hypothesis** (the replacement for `Equip486(i)`):
(i′)_avg with constant `β`, plus (ii) out-of-span `L²` verbatim. -/
def EquipAvg487 {N r : ℕ} [NeZero N] (γ : Fin r → AddChar (ZMod N) ℂ)
    (S : Finset (ZMod N)) (α θ β : ℝ) : Prop :=
  S.Nonempty ∧
  ((Sub38ExtensionEnergy.twoS38 S).card : ℝ) / (N : ℝ) = α ∧
  0 < α ∧ 0 ≤ θ ∧ α / 4 < β ∧
  (∀ V ⊆ S, β * (V.card : ℝ) ^ 2 ≤
    ∑ a ∈ V, ∑ b ∈ V,
      fiberDens486 γ (Sub38ExtensionEnergy.twoS38 S) (a + b)) ∧
  (∑ ψ ∈ Finset.univ.filter
      (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ spanChars268 γ),
    ‖relCoeff264 (Sub38ExtensionEnergy.twoS38 S) ψ‖ ^ 2) ≤ θ

/-- Loss for the averaged form: `LamAvg487 α θ β N = (β - α/4)⁻¹ + 16θN`.
At `β = α/2`: `(α/4)⁻¹ + 16θN = 4/α + 16θN = Lam486 α θ N`. -/
noncomputable def LamAvg487 (α θ β : ℝ) (N : ℕ) : ℝ :=
  (β - α / 4)⁻¹ + 16 * θ * (N : ℝ)

/-- Pointwise (i) ⇒ averaged (i′)_avg (with `β = α/2`). -/
theorem equipAvg_of_equip486 {N r : ℕ} [NeZero N]
    {γ : Fin r → AddChar (ZMod N) ℂ} {S : Finset (ZMod N)} {α θ : ℝ}
    (hE : Equip486 γ S α θ) : EquipAvg487 γ S α θ (α / 2) := by
  classical
  obtain ⟨hSne, hαeq, hαpos, hθnn, hfiber, houtL2⟩ := hE
  refine ⟨hSne, hαeq, hαpos, hθnn, by linarith, ?_, houtL2⟩
  intro V _
  have hconst : (∑ a ∈ V, ∑ b ∈ V, (α / 2 : ℝ)) = α / 2 * (V.card : ℝ) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul, pow_two]
    ring
  rw [← hconst]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  exact (hfiber (a + b)).1

/-- **Out-of-span squared bound from (ii) alone** (Sub507
`norm_out_sq_le486`, reproved with `Equip486` replaced by its (ii)
component; proof verbatim otherwise). -/
theorem norm_out_sq_le487 {N r : ℕ} [NeZero N]
    {γ : Fin r → AddChar (ZMod N) ℂ} {S : Finset (ZMod N)} {α θ : ℝ}
    (hSne : S.Nonempty)
    (hαeq : ((Sub38ExtensionEnergy.twoS38 S).card : ℝ) / (N : ℝ) = α)
    (houtL2 : (∑ ψ ∈ Finset.univ.filter
        (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ spanChars268 γ),
      ‖relCoeff264 (Sub38ExtensionEnergy.twoS38 S) ψ‖ ^ 2) ≤ θ)
    (V : Finset (ZMod N)) :
    ‖(N : ℂ) ^ 2 * ∑ ψ ∈ Finset.univ.filter
        (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ spanChars268 γ),
        (fourierCoeff (ind56 V) ψ) ^ 2
          * (starRingEnd ℂ)
              (fourierCoeff (ind56 (Sub38ExtensionEnergy.twoS38 S)) ψ)‖ ^ 2
      ≤ α ^ 2 * θ * (V.card : ℝ) ^ 3 * (N : ℝ) := by
  classical
  set T : Finset (ZMod N) := Sub38ExtensionEnergy.twoS38 S with hTdef
  set Out : Finset (AddChar (ZMod N) ℂ) :=
    Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ spanChars268 γ)
    with hOutdef
  have hTne : T.Nonempty := hSne.image _
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hnorm_le : ‖(N : ℂ) ^ 2 * ∑ ψ ∈ Out,
        (fourierCoeff (ind56 V) ψ) ^ 2
          * (starRingEnd ℂ) (fourierCoeff (ind56 T) ψ)‖
      ≤ (N : ℝ) ^ 2 * ∑ ψ ∈ Out,
          ‖fourierCoeff (ind56 V) ψ‖ ^ 2 * ‖fourierCoeff (ind56 T) ψ‖ := by
    calc ‖(N : ℂ) ^ 2 * ∑ ψ ∈ Out,
          (fourierCoeff (ind56 V) ψ) ^ 2
            * (starRingEnd ℂ) (fourierCoeff (ind56 T) ψ)‖
        = (N : ℝ) ^ 2 * ‖∑ ψ ∈ Out,
            (fourierCoeff (ind56 V) ψ) ^ 2
              * (starRingEnd ℂ) (fourierCoeff (ind56 T) ψ)‖ := by
          simp [norm_mul, norm_pow]
      _ ≤ (N : ℝ) ^ 2 * ∑ ψ ∈ Out,
            ‖(fourierCoeff (ind56 V) ψ) ^ 2
              * (starRingEnd ℂ) (fourierCoeff (ind56 T) ψ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = (N : ℝ) ^ 2 * ∑ ψ ∈ Out,
            ‖fourierCoeff (ind56 V) ψ‖ ^ 2
              * ‖fourierCoeff (ind56 T) ψ‖ := by
          congr 1
          apply Finset.sum_congr rfl
          intro ψ _
          simp [norm_mul, norm_pow, Complex.norm_conj]
  have hCS : (∑ ψ ∈ Out,
        ‖fourierCoeff (ind56 V) ψ‖ ^ 2 * ‖fourierCoeff (ind56 T) ψ‖) ^ 2
      ≤ (∑ ψ ∈ Out, ‖fourierCoeff (ind56 V) ψ‖ ^ 4)
        * (∑ ψ ∈ Out, ‖fourierCoeff (ind56 T) ψ‖ ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Out
      (fun ψ => ‖fourierCoeff (ind56 V) ψ‖ ^ 2)
      (fun ψ => ‖fourierCoeff (ind56 T) ψ‖)
    have heq : (∑ ψ ∈ Out, (‖fourierCoeff (ind56 V) ψ‖ ^ 2) ^ 2)
        = ∑ ψ ∈ Out, ‖fourierCoeff (ind56 V) ψ‖ ^ 4 := by
      apply Finset.sum_congr rfl
      intro ψ _
      rw [← pow_mul]
    rwa [heq] at h
  have hV4 : (∑ ψ ∈ Out, ‖fourierCoeff (ind56 V) ψ‖ ^ 4)
      ≤ (V.card : ℝ) ^ 3 / (N : ℝ) ^ 3 := by
    refine le_trans ?_ (sum_norm_fourierCoeff_ind56_pow_four_le V)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun ψ _ _ => pow_nonneg (norm_nonneg _) _)
  have hT2 : (∑ ψ ∈ Out, ‖fourierCoeff (ind56 T) ψ‖ ^ 2) ≤ α ^ 2 * θ := by
    calc (∑ ψ ∈ Out, ‖fourierCoeff (ind56 T) ψ‖ ^ 2)
        = α ^ 2 * ∑ ψ ∈ Out, ‖relCoeff264 T ψ‖ ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ψ _
          rw [norm_fourierCoeff_ind56_sq_eq486 hTne hαeq ψ]
      _ ≤ α ^ 2 * θ :=
          mul_le_mul_of_nonneg_left houtL2 (sq_nonneg α)
  have hSnn : (0 : ℝ) ≤ ∑ ψ ∈ Out,
      ‖fourierCoeff (ind56 V) ψ‖ ^ 2 * ‖fourierCoeff (ind56 T) ψ‖ :=
    Finset.sum_nonneg fun ψ _ => mul_nonneg (pow_nonneg (norm_nonneg _) _)
      (norm_nonneg _)
  calc ‖(N : ℂ) ^ 2 * ∑ ψ ∈ Out,
        (fourierCoeff (ind56 V) ψ) ^ 2
          * (starRingEnd ℂ) (fourierCoeff (ind56 T) ψ)‖ ^ 2
      ≤ ((N : ℝ) ^ 2 * ∑ ψ ∈ Out,
          ‖fourierCoeff (ind56 V) ψ‖ ^ 2
            * ‖fourierCoeff (ind56 T) ψ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = (N : ℝ) ^ 4 * (∑ ψ ∈ Out,
          ‖fourierCoeff (ind56 V) ψ‖ ^ 2
            * ‖fourierCoeff (ind56 T) ψ‖) ^ 2 := by ring
    _ ≤ (N : ℝ) ^ 4 * (((V.card : ℝ) ^ 3 / (N : ℝ) ^ 3) * (α ^ 2 * θ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine le_trans hCS ?_
        exact mul_le_mul hV4 hT2
          (Finset.sum_nonneg fun ψ _ => pow_nonneg (norm_nonneg _) 2)
          (by positivity)
    _ = α ^ 2 * θ * (V.card : ℝ) ^ 3 * (N : ℝ) := by
        field_simp [hNpos.ne']

/-- **Large-`V` bound from (i′)_avg** (Sub507 `pairSet_ge_of_large486`,
with the pointwise step `hspan_ge` replaced by (i′)_avg). -/
theorem pairSet_ge_of_large487 {N r : ℕ} [NeZero N]
    {γ : Fin r → AddChar (ZMod N) ℂ} {S : Finset (ZMod N)} {α θ β : ℝ}
    (hE : EquipAvg487 γ S α θ β) (V : Finset (ZMod N)) (hVS : V ⊆ S)
    (hVlarge : 16 * θ * (N : ℝ) ≤ (V.card : ℝ)) :
    (β - α / 4) * (V.card : ℝ) ^ 2 ≤ Sub241cPairstep.pairSet241c S V := by
  classical
  have hE0 := hE
  obtain ⟨hSne, hαeq, hαpos, _hθnn, _hβlt, havg, houtL2⟩ := hE0
  set T : Finset (ZMod N) := Sub38ExtensionEnergy.twoS38 S with hTdef
  set Out : Finset (AddChar (ZMod N) ℂ) :=
    Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ spanChars268 γ)
    with hOutdef
  set outTerm : ℂ := (N : ℂ) ^ 2 * ∑ ψ ∈ Out,
    (fourierCoeff (ind56 V) ψ) ^ 2
      * (starRingEnd ℂ) (fourierCoeff (ind56 T) ψ) with houtdef
  have hsplit : ((Sub241cPairstep.pairSet241c S V : ℝ) : ℂ)
      = (((∑ a ∈ V, ∑ b ∈ V, fiberDens486 γ T (a + b)) : ℝ) : ℂ)
        + outTerm := by
    calc ((Sub241cPairstep.pairSet241c S V : ℝ) : ℂ)
        = (N : ℂ) ^ 2 * ∑ ψ : AddChar (ZMod N) ℂ,
            (fourierCoeff (ind56 V) ψ) ^ 2
              * (starRingEnd ℂ) (fourierCoeff (ind56 T) ψ) :=
          pairSet_fourier486 S V
      _ = (N : ℂ) ^ 2 * ∑ ψ ∈ spanChars268 γ,
              (fourierCoeff (ind56 V) ψ) ^ 2
                * (starRingEnd ℂ) (fourierCoeff (ind56 T) ψ)
            + outTerm := by
          rw [houtdef, ← mul_add]
          congr 1
          have hfilter : Finset.univ.filter
              (fun ψ : AddChar (ZMod N) ℂ => ψ ∈ spanChars268 γ)
              = spanChars268 γ := by
            ext ψ
            simp
          have h := Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun ψ : AddChar (ZMod N) ℂ => ψ ∈ spanChars268 γ)
            (fun ψ => (fourierCoeff (ind56 V) ψ) ^ 2
              * (starRingEnd ℂ) (fourierCoeff (ind56 T) ψ))
          rw [hfilter] at h
          exact h.symm
      _ = (((∑ a ∈ V, ∑ b ∈ V, fiberDens486 γ T (a + b)) : ℝ) : ℂ)
            + outTerm := by
          rw [← spanPart_eq_fiber486 γ S V]
  have hspan_ge : β * (V.card : ℝ) ^ 2
      ≤ ∑ a ∈ V, ∑ b ∈ V, fiberDens486 γ T (a + b) := havg V hVS
  have hout_norm : ‖outTerm‖ ≤ α * (V.card : ℝ) ^ 2 / 4 := by
    have hsq := norm_out_sq_le487 hSne hαeq houtL2 V
    have hle2 : α ^ 2 * θ * (V.card : ℝ) ^ 3 * (N : ℝ)
        ≤ (α * (V.card : ℝ) ^ 2 / 4) ^ 2 := by
      have hθN : θ * (N : ℝ) ≤ (V.card : ℝ) / 16 := by linarith [hVlarge]
      calc α ^ 2 * θ * (V.card : ℝ) ^ 3 * (N : ℝ)
          = (α ^ 2 * (V.card : ℝ) ^ 3) * (θ * (N : ℝ)) := by ring
        _ ≤ (α ^ 2 * (V.card : ℝ) ^ 3) * ((V.card : ℝ) / 16) :=
            mul_le_mul_of_nonneg_left hθN (by positivity)
        _ = (α * (V.card : ℝ) ^ 2 / 4) ^ 2 := by ring
    have habs := abs_le_of_sq_le_sq (le_trans hsq hle2)
      (div_nonneg (mul_nonneg hαpos.le (pow_nonneg (Nat.cast_nonneg _) _))
        (by norm_num))
    rwa [abs_of_nonneg (norm_nonneg _)] at habs
  have hreal : Sub241cPairstep.pairSet241c S V
      = (∑ a ∈ V, ∑ b ∈ V, fiberDens486 γ T (a + b)) + outTerm.re := by
    have h := congrArg Complex.re hsplit
    simp only [Complex.add_re, Complex.ofReal_re] at h
    exact h
  have hre_out : -(α * (V.card : ℝ) ^ 2 / 4) ≤ outTerm.re := by
    have h1 : |outTerm.re| ≤ ‖outTerm‖ := Complex.abs_re_le_norm _
    have h2 : -|outTerm.re| ≤ outTerm.re := neg_abs_le _
    linarith [h1, hout_norm, h2]
  rw [hreal]
  linarith [hspan_ge, hre_out]

/-- **Uniform ZMod bound from (i′)_avg** (`uniformZMod486` with
`Equip486(i)` replaced by (i′)_avg; same `16θN` diagonal term). -/
theorem uniformZModAvg487 {N r : ℕ} [NeZero N]
    {γ : Fin r → AddChar (ZMod N) ℂ} {S : Finset (ZMod N)} {α θ β : ℝ}
    (hE : EquipAvg487 γ S α θ β) :
    ∀ V ⊆ S, (V.card : ℝ) ^ 2
      ≤ LamAvg487 α θ β N * Sub241cPairstep.pairSet241c S V := by
  classical
  have hE0 := hE
  obtain ⟨_hSne, _hαeq, hαpos, hθnn, hβlt, _havg, _houtL2⟩ := hE0
  intro V hVS
  have hcpos : (0 : ℝ) < β - α / 4 := by linarith [hβlt]
  have hpairnn : (0 : ℝ) ≤ Sub241cPairstep.pairSet241c S V := by
    unfold Sub241cPairstep.pairSet241c
    positivity
  have hMnn : (0 : ℝ) ≤ 16 * θ * (N : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) hθnn) (Nat.cast_nonneg _)
  have hcinvnn : (0 : ℝ) ≤ (β - α / 4)⁻¹ := inv_nonneg.mpr hcpos.le
  by_cases hlarge : 16 * θ * (N : ℝ) ≤ (V.card : ℝ)
  · have hge := pairSet_ge_of_large487 hE V hVS hlarge
    have h1 : (V.card : ℝ) ^ 2
        ≤ (β - α / 4)⁻¹ * Sub241cPairstep.pairSet241c S V := by
      calc (V.card : ℝ) ^ 2
          = (β - α / 4)⁻¹ * ((β - α / 4) * (V.card : ℝ) ^ 2) := by
            rw [← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
        _ ≤ (β - α / 4)⁻¹ * Sub241cPairstep.pairSet241c S V :=
            mul_le_mul_of_nonneg_left hge hcinvnn
    refine le_trans h1 ?_
    apply mul_le_mul_of_nonneg_right _ hpairnn
    unfold LamAvg487
    linarith [hMnn]
  · push_neg at hlarge
    have hdiag := Sub241cPairstep.card_le_pairSet241c hVS
    calc (V.card : ℝ) ^ 2
        = (V.card : ℝ) * (V.card : ℝ) := pow_two _
      _ ≤ (16 * θ * (N : ℝ)) * (V.card : ℝ) :=
          mul_le_mul_of_nonneg_right hlarge.le (Nat.cast_nonneg _)
      _ ≤ (16 * θ * (N : ℝ)) * Sub241cPairstep.pairSet241c S V :=
          mul_le_mul_of_nonneg_left hdiag hMnn
      _ ≤ LamAvg487 α θ β N * Sub241cPairstep.pairSet241c S V := by
          apply mul_le_mul_of_nonneg_right _ hpairnn
          unfold LamAvg487
          linarith [hcinvnn]

/-! ## §5. Smoothed averaged bound + transfer ⇒ (i′)_avg (the sampler-facing form) -/

/-- Smoothed averaged lower bound: the `V+V`-average of the Bohr-smoothed
density `F_{Bohr(ρ')}(2S)` is at least `(α/2)|V|²`. This is the form the
sampler/smoothing package would have to supply; it is *not* implied by
`DefectAvg486` (§2). -/
def SmoothAvg487 {N r : ℕ} [NeZero N] (γ : Fin r → AddChar (ZMod N) ℂ)
    (S : Finset (ZMod N)) (α ρ' : ℝ) : Prop :=
  ∀ V ⊆ S, α / 2 * (V.card : ℝ) ^ 2 ≤
    ∑ a ∈ V, ∑ b ∈ V,
      smooth487 (bohrSet (Finset.univ.image γ) ρ')
        (Sub38ExtensionEnergy.twoS38 S) (a + b)

/-- Transfer bound: replacing the smoothed density by the fibre density
in the `V+V` average costs at most `err·|V|²`. This is the `epsp`-sized
term a quantitative sampler argument would need to produce (see `.md` §5);
`DefectAvg486` with Bohr `L` does not produce it (§2). -/
def Transfer487 {N r : ℕ} [NeZero N] (γ : Fin r → AddChar (ZMod N) ℂ)
    (S : Finset (ZMod N)) (err ρ' : ℝ) : Prop :=
  ∀ V ⊆ S,
    |(∑ a ∈ V, ∑ b ∈ V,
        smooth487 (bohrSet (Finset.univ.image γ) ρ')
          (Sub38ExtensionEnergy.twoS38 S) (a + b)) -
      (∑ a ∈ V, ∑ b ∈ V,
        fiberDens486 γ (Sub38ExtensionEnergy.twoS38 S) (a + b))| ≤
      err * (V.card : ℝ) ^ 2

theorem fiberAvg_lower_of_smooth_transfer487 {N r : ℕ} [NeZero N]
    {γ : Fin r → AddChar (ZMod N) ℂ} {S : Finset (ZMod N)} {α err ρ' : ℝ}
    (hSm : SmoothAvg487 γ S α ρ') (hTr : Transfer487 γ S err ρ')
    {V : Finset (ZMod N)} (hVS : V ⊆ S) :
    (α / 2 - err) * (V.card : ℝ) ^ 2 ≤
      ∑ a ∈ V, ∑ b ∈ V,
        fiberDens486 γ (Sub38ExtensionEnergy.twoS38 S) (a + b) := by
  have h1 := hSm V hVS
  have h2 := hTr V hVS
  rw [abs_le] at h2
  linarith [h2.2, h1]

/-- **Conditional (i′) from smoothing + transfer**: under
`SmoothAvg487` and `Transfer487` with `err < α/4`, the averaged hypothesis
`EquipAvg487` holds with `β = α/2 - err`, hence `uniformZModAvg487`
applies with loss `(α/4 - err)⁻¹ + 16θN`. -/
theorem equipAvg_of_smooth_transfer487 {N r : ℕ} [NeZero N]
    {γ : Fin r → AddChar (ZMod N) ℂ} {S : Finset (ZMod N)} {α θ err ρ' : ℝ}
    (hSne : S.Nonempty)
    (hαeq : ((Sub38ExtensionEnergy.twoS38 S).card : ℝ) / (N : ℝ) = α)
    (hαpos : 0 < α) (hθnn : 0 ≤ θ)
    (houtL2 : (∑ ψ ∈ Finset.univ.filter
        (fun ψ : AddChar (ZMod N) ℂ => ψ ∉ spanChars268 γ),
      ‖relCoeff264 (Sub38ExtensionEnergy.twoS38 S) ψ‖ ^ 2) ≤ θ)
    (herr : err < α / 4)
    (hSm : SmoothAvg487 γ S α ρ') (hTr : Transfer487 γ S err ρ') :
    EquipAvg487 γ S α θ (α / 2 - err) := by
  refine ⟨hSne, hαeq, hαpos, hθnn, by linarith, ?_, houtL2⟩
  intro V hVS
  exact fiberAvg_lower_of_smooth_transfer487 hSm hTr hVS

end Erdos787Analytic.Sub510Fibre

#print axioms Erdos787Analytic.Sub510Fibre.pointwise_fiber_lower_false487
#print axioms Erdos787Analytic.Sub510Fibre.avg_fiber_lower_S_false487
#print axioms Erdos787Analytic.Sub510Fibre.norm_relCoeff_S487_psi487
#print axioms Erdos787Analytic.Sub510Fibre.exists_bohrSet_eq_coordKer487
#print axioms Erdos787Analytic.Sub510Fibre.exists_defectAvg486_zero487
#print axioms Erdos787Analytic.Sub510Fibre.smooth487_eq_avg487
#print axioms Erdos787Analytic.Sub510Fibre.smooth487_bohr_add_ker487
#print axioms Erdos787Analytic.Sub510Fibre.uniformZModAvg487
#print axioms Erdos787Analytic.Sub510Fibre.equipAvg_of_smooth_transfer487
