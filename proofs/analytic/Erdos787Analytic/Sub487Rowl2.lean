import Erdos787Analytic.Sub478Parseval
import Erdos787Analytic.Sub481Ledger
import Erdos787Analytic.Sub463LayerCake

/-!
# Sub482 — can the pointwise trim row condition improve the CS `τE` gain?

Scratch only: `C:\Temp\opencode\sub482_rowl2.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub487Rowl2`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub482_rowl2.lean` (retry once). No admitted proofs.

## Question

Setup (task): `B = Bohr(Γ,ρ)`, `W,X',T ⊆ B`, `T ⊆ W`,
`g(x) = E_{y∈X'} 1_W(x+y)/γ_W` (`rowMean460`, Sub463),
`ĝ(χ) = α_B·rel_W(χ)·conj(rel_{X'}χ)` (`fourierCoeff_rowMean460`, Sub463),
`α_B = |B|/|G|`, `γ_W = |W|/|B|`.  Known (Sub470):
`Σ_{χ≠0}|ĝχ|² = E_G(g-α_B)²` and `E_T`-deviation `Δ` gives
`Σ ≥ |T|Δ²/|G|`, hence (Cauchy–Schwarz / spectral mass)
`M² ≥ Δ²·α_{X'}·δ_T` for `M = max_{χ≠0}|rel_Wχ|`
(`α_{X'} = |X'|/|B|`, `δ_T = |T|/|B|`; scaled form `Δ_s = Δ/α_B`:
`M² ≥ Δ_s²α_B²α_{X'}δ_T`).  New inputs to exploit:
(i) `∀x∈T, g(x) < 1-1/d` (pointwise row condition, `trim438_spec438`
bad rows); (ii) `T ⊆ W`; (iii) `|T| ≥ (η/k)|W|`.
Target tested: `M_out² ≥ c·Δ²·(α_{X'}/α_W)·α_B^{-e}` (any fixed
`c>0`, any `e`, capped at `1/16` or not), `M_out` over
out-of-span `χ ∉ spanChars268 Γ`, and the split version using
Sub478 `parsevalCentred476` (in-span centred fluctuation
`⇒` coset gain `α_B·E`).

## Verdict (proved below)

**No improvement is possible from (i)–(iii) alone.**  §§1–2 prove
the best available positive forms (pointwise `Σ_T g² ≤ Σ_T g`;
CS single-`χ`; fluctuation lower bound; centred coset gain
`α_B·E` via Sub478).  §3–§5 construct, for every `t`, a bent-graph
family on `G_t = (ZMod2)^t × (ZMod2)^t × ZMod2 × ZMod2` with
`Γ` = last-coordinate character, `ρ=1/2`, `B = {s=0}` (`α_B=1/2`),
`W` = graph of `x·y` (`γ_W=1/2`), `X' = B∖W` (`α_{X'}=1/2`),
`T={0}` (`T⊆W`, `|T|/|W| = 2^{-2t}`) such that

* `g ≡ 0` on `T` (row condition with any `d`, deviation
  `Δ = |E_T g - α_B| = 1/2`, scaled deviation `1`),
* centred in-span energy `E = 0` (every span character is `1`
  on `B ⊇ W`, so `rel_W = rel_B = 1` on `span∖{0}`),
* `‖rel_W χ‖ ≤ 2^{-t}` for every out-of-span `χ` (Walsh bound
  for `x·y`: the `χ`-sum over the graph is `0` or `±2^t`).

Hence `M_out² ≤ 2^{-2t}` while the target RHS
`min(1/16, c·Δ²·(α_{X'}/α_W)·α_B^{-e}) = min(1/16, c·2^{e-2})`
is a fixed positive constant: choosing `t` large refutes the
target for every `c>0`, `e` (`no_improved482`), capped or not,
for the out-of-span branch and simultaneously for the coset
branch (`α_B·E = 0`).  The family saturates CS for `M_out` up
to the constant `16`: `M_out² ≤ 2^{-2t} = 16·Δ²α_{X'}δ_T`
(`cs_saturation482`).  So the `δ_T` (equivalently `α_B²` in
scaled form) loss in CS is sharp under (i)–(iii); the pointwise
bound only gives the *upper* bound `Σ_T g² ≤ Σ_T g`
(`sum_sq_le_sum_row482`), the wrong direction to improve the
Jensen lower bound, and on the family `g≡0` on `T` both are
equalities.  Note the family satisfies exactly the listed
inputs (i)–(iii) plus `B=Bohr(Γ,ρ)`, `W,X',T⊆B`, `T⊆W`;
regularity/sampler hypotheses are not among the listed inputs
(sibling scratch `sub482_prodcond.*` was absent at start).

## Ledger (Sub481: `e_max = 13`, `α ≥ c·k^{-724}`)

Target `e=0` form would give gain `ε²·δc ≍ k^{-7}` (`ε=eps452`,
`δc=deltac452`; §6 `ledger_e0_482`), exponent `7 ≤ 13`: it
*would* fit the budget — but it is false by §5.  The CS gain
`ε²·α·δB` floors to `k^{-731}` (`731 = 4+724+3`;
`ledger_cs482`), `731 > 13`, fatal (Sub481
`budget_lt_cost_alphaDelta476`): required exponent is `≤13`,
CS gives `731` (unscaled) resp. an extra `α_B²` factor
(scaled, `scaled_cs_factor482`).  No α-independent improvement
exists under (i)–(iii).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub463LayerCake
open Erdos787Analytic.Sub473Coset
open Erdos787Analytic.Sub478Parseval
open Erdos787Analytic.Sub481Ledger
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub454Final
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub314Iiiv

namespace Erdos787Analytic.Sub487Rowl2

noncomputable section

set_option maxHeartbeats 1500000

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. The pointwise row bound: an upper bound on `Σ_T g²`, not a lower bound -/

/-- **Pointwise row bound (§1 idea, tested):** if `g ≤ 1` on `T`
(from (i) `g < 1-1/d`) and `g ≥ 0` everywhere (`rowMean460_nonneg`),
then `Σ_{x∈T} g(x)² ≤ Σ_{x∈T} g(x)`.  This bounds the `T`-fluctuation
from *above* (`Σ_T(g-α)² ≤ Σ_T g - 2αΣ_T g + |T|α²` by expansion);
it cannot improve the Jensen *lower* bound
`Σ_T(g-α)² ≥ |T|(E_T g - α)²` used in Sub470 `fluctuation_ge_deviation464`.
On the §5 family `g ≡ 0` on `T` and both bounds are equalities. -/
theorem sum_sq_le_sum_row482 {B W X' T : Finset G}
    (hrow : ∀ x ∈ T, rowMean460 B W X' x ≤ 1) :
    (∑ x ∈ T, (rowMean460 B W X' x) ^ 2) ≤ ∑ x ∈ T, rowMean460 B W X' x := by
  refine Finset.sum_le_sum fun x hx => ?_
  have hg := rowMean460_nonneg (B := B) (W := W) (X' := X') x
  calc (rowMean460 B W X' x) ^ 2
      = rowMean460 B W X' x * rowMean460 B W X' x := by ring
    _ ≤ 1 * rowMean460 B W X' x :=
        mul_le_mul_of_nonneg_right (hrow x hx) hg
    _ = rowMean460 B W X' x := one_mul _

/-- **Fluctuation lower bound (§1, Sub470 wrappers):**
`Σ_{χ≠0}|ĝχ|² ≥ |T|Δ²/|G|` from `fluctuation_parseval464` +
`fluctuation_ge_deviation464`. -/
theorem fluctuation_lower482 {B W X' T : Finset G}
    (hB : B.Nonempty) (hW : W.Nonempty) (hX' : X'.Nonempty) (hT : T.Nonempty)
    {Δ : ℝ} (hΔnn : 0 ≤ Δ)
    (hΔ : Δ ≤ |discNorm442 B W X' T -
      (B.card : ℝ) / (Fintype.card G : ℝ)|) :
    (T.card : ℝ) * Δ ^ 2 / (Fintype.card G : ℝ) ≤
      ∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ),
        ‖fourierCoeff (rowMeanFun460 B W X') χ‖ ^ 2 := by
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  rw [Sub470Dichotomy.fluctuation_parseval464 hB hW hX']
  calc (T.card : ℝ) * Δ ^ 2 / (Fintype.card G : ℝ)
      = ((Fintype.card G : ℝ))⁻¹ * ((T.card : ℝ) * Δ ^ 2) := by
        rw [div_eq_mul_inv]; ring
    _ ≤ ((Fintype.card G : ℝ))⁻¹ *
          ∑ x : G, (rowMean460 B W X' x -
            (B.card : ℝ) / (Fintype.card G : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Sub470Dichotomy.fluctuation_ge_deviation464 hX' hT hΔnn hΔ)
          (inv_nonneg.mpr hNpos.le)

/-! ## §2. Best positive forms: CS single-`χ` and centred coset gain -/

/-- **CS single-character form (best provable from deviation):**
some `χ ≠ 0` (no span restriction) has
`Δ²·α_{X'}·δ_T ≤ ‖rel_Wχ‖²`, from Sub446
`exists_large_relCoeff_of_deviation442` + the density hypotheses
(Sub470 `dichotomy464b` algebra).  §5 shows the `δ_T` factor
(scaled: `α_B²δ_T`) cannot be removed using (i)–(iii). -/
theorem cs_single482 {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} (hρ0 : 0 < ρ)
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty) (hT : T.Nonempty)
    {αX δB Δ : ℝ} (hα : 0 ≤ αX) (hδ : 0 ≤ δB) (hΔnn : 0 ≤ Δ)
    (hX'dens : αX ≤ (X'.card : ℝ) / ((bohrSet Γ ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) / ((bohrSet Γ ρ).card : ℝ))
    (hs : (Finset.univ.erase (0 : AddChar G ℂ)).Nonempty)
    (hΔ : Δ ≤ |discNorm442 (bohrSet Γ ρ) W X' T -
      ((bohrSet Γ ρ).card : ℝ) / (Fintype.card G : ℝ)|) :
    ∃ χ : AddChar G ℂ, χ ≠ 0 ∧ Δ ^ 2 * (αX * δB) ≤ ‖relCoeff264 W χ‖ ^ 2 := by
  classical
  set B := bohrSet Γ ρ with hBdef
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_bohrSet hρ0.le⟩
  obtain ⟨χ, _hχne, hlarge⟩ :=
    exists_large_relCoeff_of_deviation442 hρ0 hW hX' hT hs hΔnn hΔ
  have hX'pos : (0 : ℝ) < (X'.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hX'
  have hαB : αX * (B.card : ℝ) ≤ (X'.card : ℝ) :=
    (le_div_iff₀ hBpos).mp hX'dens
  have hδB' : δB * (B.card : ℝ) ≤ (T.card : ℝ) :=
    (le_div_iff₀ hBpos).mp hδdens
  have hprod : (αX * (B.card : ℝ)) * (δB * (B.card : ℝ)) ≤
      (X'.card : ℝ) * (T.card : ℝ) :=
    mul_le_mul hαB hδB' (mul_nonneg hδ hBpos.le) hX'pos.le
  have hrel : Δ ^ 2 * αX * δB ≤ ‖relCoeff264 W χ‖ ^ 2 := by
    have hΔ2nn : (0 : ℝ) ≤ Δ ^ 2 := sq_nonneg _
    have hprodΔ : (Δ ^ 2 * αX * δB) * (B.card : ℝ) ^ 2 ≤
        Δ ^ 2 * ((X'.card : ℝ) * (T.card : ℝ)) := by
      calc (Δ ^ 2 * αX * δB) * (B.card : ℝ) ^ 2
          = Δ ^ 2 * ((αX * (B.card : ℝ)) * (δB * (B.card : ℝ))) := by ring
        _ ≤ Δ ^ 2 * ((X'.card : ℝ) * (T.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod hΔ2nn
    have hle : (Δ ^ 2 * αX * δB) * (B.card : ℝ) ^ 2 ≤
        ‖relCoeff264 W χ‖ ^ 2 * (B.card : ℝ) ^ 2 := by
      refine le_trans hprodΔ ?_
      calc Δ ^ 2 * ((X'.card : ℝ) * (T.card : ℝ))
          = Δ ^ 2 * ((T.card : ℝ) * (X'.card : ℝ)) := by ring
        _ ≤ (B.card : ℝ) ^ 2 * ‖relCoeff264 W χ‖ ^ 2 := hlarge
        _ = ‖relCoeff264 W χ‖ ^ 2 * (B.card : ℝ) ^ 2 := by ring
    exact (mul_le_mul_iff_left₀ (pow_pos hBpos 2)).mp hle
  exact ⟨χ, _hχne, by
    have heq : Δ ^ 2 * (αX * δB) = Δ ^ 2 * αX * δB := by ring
    rwa [heq]⟩

/-- **Centred coset gain (Sub478 + Sub473):** in-span centred
energy `E` forces a `coordKer`-coset density
`≥ γ_W(1 + α_B·E)`.  The `α_B` factor here is the §5-sharp loss:
on the family `E = 0` with scaled deviation `1`, so no
`E`-lower bound from `Δ`+(i)–(iii) exists. -/
theorem coset_gain482 {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {W : Finset G} (hW : W.Nonempty)
    (hWsub : W ⊆ bohrSet (Finset.univ.image γ) ρ) :
    ∃ c ∈ bohrSet (Finset.univ.image γ) ρ,
      ((W.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) *
          (1 + (((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
            (Fintype.card G : ℝ)) *
            centredEnergy471 γ W (bohrSet (Finset.univ.image γ) ρ)) ≤
        cosetDens471 γ W c :=
  exists_cosetDens_ge471 γ hρ hW hWsub (parsevalCentred476 γ hρ hW hWsub)

/-! ## §3. The bent-graph family: definitions and basic data -/

/-- The exponent-2 group of the family: `(ZMod2)^t × (ZMod2)^t × ZMod2 × ZMod2`
(coords `x, y, z, s`; `s` is the Bohr coordinate, `z` the graph coordinate). -/
abbrev G482 (t : ℕ) := (Fin t → ZMod 2) × (Fin t → ZMod 2) × ZMod 2 × ZMod 2

/-- Parity character of `ZMod 2` (`(-1)^a`). -/
noncomputable def par482 : AddChar (ZMod 2) ℂ :=
  AddChar.zmodChar 2 (show ((-1 : ℂ)) ^ 2 = 1 by norm_num)

theorem par482_apply482 (a : ZMod 2) : par482 a = (-1 : ℂ) ^ a.val :=
  AddChar.zmodChar_apply _ a

theorem zmod2_cases482 (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  exact h a

theorem val_one482 : ((1 : ZMod 2).val) = 1 := by decide

theorem par482_eq_one_iff482 {a : ZMod 2} : par482 a = 1 ↔ a = 0 := by
  constructor
  · intro h
    rcases zmod2_cases482 a with rfl | rfl
    · rfl
    · rw [par482_apply482, val_one482] at h
      norm_num at h
  · rintro rfl
    simp [par482_apply482]

theorem par482_pm482 (a : ZMod 2) : par482 a = 1 ∨ par482 a = -1 := by
  rcases zmod2_cases482 a with rfl | rfl
  · exact Or.inl (by simp [par482_apply482])
  · refine Or.inr ?_
    rw [par482_apply482, val_one482]
    norm_num

/-- Projection to the Bohr coordinate `s`. -/
def projS482 (t : ℕ) : G482 t →+ ZMod 2 where
  toFun := fun v => v.2.2.2
  map_zero' := rfl
  map_add' := fun _ _ => rfl

/-- The Bohr family: `γ` = the `s`-parity character (`Fin 1`). -/
noncomputable def gammaS482 (t : ℕ) : Fin 1 → AddChar (G482 t) ℂ :=
  fun _ => par482.compAddMonoidHom (projS482 t)

theorem gammaS482_apply482 (t : ℕ) (i : Fin 1) (v : G482 t) :
    gammaS482 t i v = par482 v.2.2.2 := rfl

/-- Dot product over `ZMod 2`. -/
def dot482 {t : ℕ} (x y : Fin t → ZMod 2) : ZMod 2 :=
  ∑ i, x i * y i

/-- Bent graph point `(x, y, x·y, 0)`. -/
def bentPt482 {t : ℕ} (p : (Fin t → ZMod 2) × (Fin t → ZMod 2)) : G482 t :=
  (p.1, p.2, dot482 p.1 p.2, 0)

/-- `W`: bent graph (size `2^{2t}`). -/
noncomputable def W482 (t : ℕ) : Finset (G482 t) :=
  Finset.univ.image bentPt482

/-- `B = Bohr({s-char}, 1/2)`: the `s = 0` hyperplane (size `2^{2t+1}`). -/
noncomputable def B482 (t : ℕ) : Finset (G482 t) :=
  bohrSet (Finset.univ.image (gammaS482 t)) (1 / 2)

/-- `X' = B ∖ W` (size `2^{2t}`). -/
noncomputable def X482 (t : ℕ) : Finset (G482 t) :=
  B482 t \ W482 t

/-- `T = {0}`. -/
noncomputable def T482 (t : ℕ) : Finset (G482 t) := {0}

/-- Basis vectors of `G482 t`. -/
def bx482 {t : ℕ} (i : Fin t) : G482 t := (Pi.single i 1, 0, 0, 0)
def by482 {t : ℕ} (i : Fin t) : G482 t := (0, Pi.single i 1, 0, 0)
def bz482 {t : ℕ} : G482 t := (0, 0, 1, 0)
def bs482 {t : ℕ} : G482 t := (0, 0, 0, 1)

theorem mem_B482 {t : ℕ} {v : G482 t} : v ∈ B482 t ↔ v.2.2.2 = 0 := by
  classical
  have himage : (Finset.univ.image (gammaS482 t)) = {gammaS482 t 0} := by
    ext χ
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      congr 1
      exact Subsingleton.elim i 0
    · rintro rfl
      exact ⟨0, rfl⟩
  unfold B482
  rw [himage, mem_bohrSet]
  constructor
  · intro h
    have h1 := h (gammaS482 t 0) (Finset.mem_singleton_self _)
    rw [gammaS482_apply482] at h1
    by_contra hs
    have hs1 : v.2.2.2 = 1 := (zmod2_cases482 v.2.2.2).resolve_left hs
    rw [hs1, par482_apply482, val_one482] at h1
    norm_num at h1
  · intro hs χ hχ
    rw [Finset.mem_singleton] at hχ
    subst hχ
    rw [gammaS482_apply482, hs]
    simp [par482_apply482]

theorem W482_subset_B482 (t : ℕ) : W482 t ⊆ B482 t := by
  intro v hv
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
  rw [mem_B482]
  rfl

theorem bentPt482_injective {t : ℕ} : Function.Injective (bentPt482 (t := t)) := by
  intro p q h
  have h1 : p.1 = q.1 := congrArg (fun v : G482 t => v.1) h
  have h2 : p.2 = q.2 := congrArg (fun v : G482 t => v.2.1) h
  exact Prod.ext h1 h2

theorem card_W482 (t : ℕ) : (W482 t).card = 2 ^ (2 * t) := by
  unfold W482
  rw [Finset.card_image_of_injective _ bentPt482_injective, Finset.card_univ,
    Fintype.card_prod]
  simp only [Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_const,
    Finset.card_univ]
  rw [← pow_add]
  congr 1
  ring

theorem B482_eq_image482 (t : ℕ) :
    B482 t = Finset.univ.image
      (fun p : ((Fin t → ZMod 2) × (Fin t → ZMod 2)) × ZMod 2 =>
        (p.1.1, p.1.2, p.2, 0)) := by
  ext v
  obtain ⟨x, y, z, s⟩ := v
  simp only [mem_B482, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hs
    exact ⟨((x, y), z), by simp [hs]⟩
  · rintro ⟨p, hp⟩
    have h2 := congrArg (fun v : G482 t => v.2.2.2) hp
    simpa using h2.symm

theorem card_B482 (t : ℕ) : (B482 t).card = 2 ^ (2 * t + 1) := by
  rw [B482_eq_image482]
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
    simp only [Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ]
    rw [show (2 * t + 1 : ℕ) = t + t + 1 by ring, pow_add, pow_add]
    simp [pow_one]
  · intro p q h
    have h1 : p.1.1 = q.1.1 := congrArg (fun v : G482 t => v.1) h
    have h2 : p.1.2 = q.1.2 := congrArg (fun v : G482 t => v.2.1) h
    have h3 : p.2 = q.2 := congrArg (fun v : G482 t => v.2.2.1) h
    exact Prod.ext (Prod.ext h1 h2) h3

theorem card_X482 (t : ℕ) : (X482 t).card = 2 ^ (2 * t) := by
  unfold X482
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (W482_subset_B482 t),
    card_B482, card_W482]
  have h1 : (2 : ℕ) ^ (2 * t + 1) = 2 * 2 ^ (2 * t) := by
    rw [pow_succ]
    ring
  rw [h1]
  omega

theorem card_G482 (t : ℕ) : Fintype.card (G482 t) = 2 ^ (2 * t + 2) := by
  simp only [G482, Fintype.card_prod, Fintype.card_pi, ZMod.card,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show (2 * t + 2 : ℕ) = t + t + 1 + 1 by ring, pow_add, pow_add, pow_add]
  simp [pow_one]
  ring

theorem W482_nonempty (t : ℕ) : (W482 t).Nonempty :=
  Finset.card_pos.mp (by rw [card_W482]; positivity)

theorem B482_nonempty (t : ℕ) : (B482 t).Nonempty :=
  Finset.card_pos.mp (by rw [card_B482]; positivity)

theorem X482_nonempty (t : ℕ) : (X482 t).Nonempty :=
  Finset.card_pos.mp (by rw [card_X482]; positivity)

theorem T482_nonempty (t : ℕ) : (T482 t).Nonempty := by
  unfold T482
  exact ⟨0, Finset.mem_singleton_self 0⟩

theorem zero_mem_W482 (t : ℕ) : (0 : G482 t) ∈ W482 t := by
  unfold W482
  refine Finset.mem_image.mpr ⟨(0, 0), Finset.mem_univ _, ?_⟩
  simp [bentPt482, dot482]

theorem T482_subset_W482 (t : ℕ) : T482 t ⊆ W482 t := by
  unfold T482
  rw [Finset.singleton_subset_iff]
  exact zero_mem_W482 t

/-- `α_B = |B|/|G| = 1/2`. -/
theorem alphaB482 (t : ℕ) :
    ((B482 t).card : ℝ) / (Fintype.card (G482 t) : ℝ) = 1 / 2 := by
  rw [card_B482, card_G482]
  push_cast
  rw [show (2 * t + 2 : ℕ) = (2 * t + 1) + 1 by ring, pow_succ]
  field_simp
  ring

/-- `γ_W = |W|/|B| = 1/2`. -/
theorem gammaW482 (t : ℕ) :
    ((W482 t).card : ℝ) / ((B482 t).card : ℝ) = 1 / 2 := by
  rw [card_W482, card_B482]
  push_cast
  rw [show (2 * t + 1 : ℕ) = (2 * t) + 1 by ring, pow_succ]
  field_simp

/-- `α_{X'} = |X'|/|B| = 1/2`. -/
theorem alphaX482 (t : ℕ) :
    ((X482 t).card : ℝ) / ((B482 t).card : ℝ) = 1 / 2 := by
  rw [card_X482, card_B482]
  push_cast
  rw [show (2 * t + 1 : ℕ) = (2 * t) + 1 by ring, pow_succ]
  field_simp

/-- `δ_T = |T|/|B| = 1/2^{2t+1}`. -/
theorem deltaT482 (t : ℕ) :
    ((T482 t).card : ℝ) / ((B482 t).card : ℝ) = ((2 : ℝ) ^ (2 * t + 1))⁻¹ := by
  unfold T482
  rw [Finset.card_singleton, card_B482]
  push_cast
  rw [one_div]

/-- Size ratio (iii): `|T| = 2^{-2t}|W|`. -/
theorem card_ratio482 (t : ℕ) :
    ((T482 t).card : ℝ) = ((2 : ℝ) ^ (2 * t))⁻¹ * ((W482 t).card : ℝ) := by
  unfold T482
  rw [Finset.card_singleton, card_W482]
  push_cast
  field_simp

theorem disc482 (t : ℕ) :
    discNorm442 (B482 t) (W482 t) (X482 t) (T482 t) = 0 := by
  unfold discNorm442 T482
  rw [Finset.sum_singleton]
  have hsum : (∑ y ∈ X482 t,
      if (0 : G482 t) + y ∈ W482 t then
        (((W482 t).card : ℝ) / ((B482 t).card : ℝ))⁻¹ else 0) = 0 := by
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [zero_add, if_neg (Finset.mem_sdiff.mp hy).2]
  rw [hsum]
  simp

theorem row482 (t : ℕ) : rowMean460 (B482 t) (W482 t) (X482 t) 0 = 0 := by
  unfold rowMean460
  have hsum : (∑ y ∈ X482 t,
      if (0 : G482 t) + y ∈ W482 t then
        (((W482 t).card : ℝ) / ((B482 t).card : ℝ))⁻¹ else 0) = 0 := by
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [zero_add, if_neg (Finset.mem_sdiff.mp hy).2]
  rw [hsum]
  simp

theorem deviation482 (t : ℕ) :
    |(discNorm442 (B482 t) (W482 t) (X482 t) (T482 t)) -
      ((B482 t).card : ℝ) / (Fintype.card (G482 t) : ℝ)| = 1 / 2 := by
  rw [disc482, alphaB482]
  norm_num

/-! ## §4. Character formula, centred energy `E = 0`, Walsh bound -/

theorem char_sum482 {ι : Type*} [DecidableEq ι] {H : Type*} [AddCommGroup H]
    (χ : AddChar H ℂ) (s : Finset ι) (f : ι → H) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  induction s using Finset.induction with
  | empty => simp [χ.map_zero_eq_one]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem fst_sum482 {ι A B : Type*} [DecidableEq ι]
    [AddCommGroup A] [AddCommGroup B] (s : Finset ι) (f : ι → A × B) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Prod.fst_add, ih]

theorem snd_sum482 {ι A B : Type*} [DecidableEq ι]
    [AddCommGroup A] [AddCommGroup B] (s : Finset ι) (f : ι → A × B) :
    (∑ i ∈ s, f i).2 = ∑ i ∈ s, (f i).2 := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Prod.snd_add, ih]

theorem add_self482 {t : ℕ} (v : G482 t) : v + v = 0 := by
  obtain ⟨x, y, z, s⟩ := v
  have hpi : ∀ u : Fin t → ZMod 2, u + u = 0 := by
    intro u
    funext i
    rcases zmod2_cases482 (u i) with h | h <;>
      simp only [Pi.add_apply, Pi.zero_apply, h] <;> decide
  have hz : z + z = 0 := by
    rcases zmod2_cases482 z with h | h <;> simp [h] <;> decide
  have hs : s + s = 0 := by
    rcases zmod2_cases482 s with h | h <;> simp [h] <;> decide
  show (x, y, z, s) + (x, y, z, s) = 0
  rw [show (x, y, z, s) + (x, y, z, s) = (x + x, y + y, z + z, s + s) from rfl,
    hpi x, hpi y, hz, hs]
  rfl

theorem char_sq482 {t : ℕ} (χ : AddChar (G482 t) ℂ) (v : G482 t) :
    (χ v) ^ 2 = 1 := by
  rw [sq, ← AddChar.map_add_eq_mul, add_self482]
  exact χ.map_zero_eq_one

theorem char_pm482 {t : ℕ} (χ : AddChar (G482 t) ℂ) (v : G482 t) :
    χ v = 1 ∨ χ v = -1 :=
  sq_eq_one_iff.mp (char_sq482 χ v)

theorem conj_char482 {t : ℕ} (χ : AddChar (G482 t) ℂ) (v : G482 t) :
    (starRingEnd ℂ) (χ v) = χ v := by
  rcases char_pm482 χ v with h | h <;> simp [h]

/-- `∑ i, (x i).val • Pi.single i 1 = x` in `(Fin t → ZMod 2)`. -/
theorem sum_basis_pi482 {t : ℕ} (x : Fin t → ZMod 2) :
    (∑ i, (x i).val • Pi.single i (1 : ZMod 2)) = x := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · change (x j).val • ((Pi.single j (1 : ZMod 2) : Fin t → ZMod 2) j) = x j
    rw [Pi.single_eq_same]
    rcases zmod2_cases482 (x j) with h | h <;> simp [h]
  · intro i _ hne
    change (x i).val • ((Pi.single i (1 : ZMod 2) : Fin t → ZMod 2) j) = 0
    rw [Pi.single_apply, if_neg (fun h : j = i => hne h.symm)]
    simp
  · simp

theorem sum_bx482 {t : ℕ} (x : Fin t → ZMod 2) :
    ((x, 0, 0, 0) : G482 t) = ∑ i, (x i).val • bx482 i := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rw [fst_sum482]
    show x = ∑ i, ((x i).val • bx482 i).1
    exact (sum_basis_pi482 x).symm.trans
      (Finset.sum_congr rfl fun i _ => rfl)
  · rw [snd_sum482, fst_sum482]
    show (0 : Fin t → ZMod 2) = ∑ i, ((x i).val • bx482 i).2.1
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    show ((x i).val • (0 : Fin t → ZMod 2)) = 0
    simp
  · rw [snd_sum482, snd_sum482, fst_sum482]
    show (0 : ZMod 2) = ∑ i, ((x i).val • bx482 i).2.2.1
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    show ((x i).val • (0 : ZMod 2)) = 0
    simp
  · rw [snd_sum482, snd_sum482, snd_sum482]
    show (0 : ZMod 2) = ∑ i, ((x i).val • bx482 i).2.2.2
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    show ((x i).val • (0 : ZMod 2)) = 0
    simp

theorem sum_by482 {t : ℕ} (y : Fin t → ZMod 2) :
    ((0, y, 0, 0) : G482 t) = ∑ i, (y i).val • by482 i := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rw [fst_sum482]
    show (0 : Fin t → ZMod 2) = ∑ i, ((y i).val • by482 i).1
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    show ((y i).val • (0 : Fin t → ZMod 2)) = 0
    simp
  · rw [snd_sum482, fst_sum482]
    show y = ∑ i, ((y i).val • by482 i).2.1
    exact (sum_basis_pi482 y).symm.trans
      (Finset.sum_congr rfl fun i _ => rfl)
  · rw [snd_sum482, snd_sum482, fst_sum482]
    show (0 : ZMod 2) = ∑ i, ((y i).val • by482 i).2.2.1
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    show ((y i).val • (0 : ZMod 2)) = 0
    simp
  · rw [snd_sum482, snd_sum482, snd_sum482]
    show (0 : ZMod 2) = ∑ i, ((y i).val • by482 i).2.2.2
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    show ((y i).val • (0 : ZMod 2)) = 0
    simp

theorem sum_bz482 {t : ℕ} (z : ZMod 2) :
    ((0, 0, z, 0) : G482 t) = z.val • bz482 (t := t) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · show (0 : Fin t → ZMod 2) = z.val • (0 : Fin t → ZMod 2)
    simp
  · show (0 : Fin t → ZMod 2) = z.val • (0 : Fin t → ZMod 2)
    simp
  · show z = z.val • (1 : ZMod 2)
    rcases zmod2_cases482 z with h | h <;> simp [h]
  · show (0 : ZMod 2) = z.val • (0 : ZMod 2)
    simp

theorem sum_bs482 {t : ℕ} (s : ZMod 2) :
    ((0, 0, 0, s) : G482 t) = s.val • bs482 (t := t) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · show (0 : Fin t → ZMod 2) = s.val • (0 : Fin t → ZMod 2)
    simp
  · show (0 : Fin t → ZMod 2) = s.val • (0 : Fin t → ZMod 2)
    simp
  · show (0 : ZMod 2) = s.val • (0 : ZMod 2)
    simp
  · show s = s.val • (1 : ZMod 2)
    rcases zmod2_cases482 s with h | h <;> simp [h]

/-- Every character of `G482 t` in basis coordinates. -/
theorem char_formula482 {t : ℕ} (χ : AddChar (G482 t) ℂ) (v : G482 t) :
    χ v = (∏ i, (χ (bx482 i)) ^ (v.1 i).val) *
      (∏ i, (χ (by482 i)) ^ (v.2.1 i).val) *
      (χ bz482) ^ (v.2.2.1).val * (χ bs482) ^ (v.2.2.2).val := by
  have hsplit : v =
      ((v.1, 0, 0, 0) : G482 t) + ((0, v.2.1, 0, 0) : G482 t) +
        ((0, 0, v.2.2.1, 0) : G482 t) + ((0, 0, 0, v.2.2.2) : G482 t) := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp
  conv_lhs => rw [hsplit, sum_bx482, sum_by482, sum_bz482, sum_bs482]
  simp only [AddChar.map_add_eq_mul, char_sum482, AddChar.map_nsmul_eq_pow]

/-- Sum over `W482` in coordinates. -/
theorem sum_W482 {t : ℕ} (χ : AddChar (G482 t) ℂ) :
    (∑ w ∈ W482 t, χ w) =
      ∑ x : Fin t → ZMod 2, ∑ y : Fin t → ZMod 2,
        (∏ i, (χ (bx482 i)) ^ (x i).val) *
          (∏ i, (χ (by482 i)) ^ (y i).val) *
          (χ bz482) ^ (dot482 x y).val := by
  unfold W482
  rw [Finset.sum_image (fun p _ q _ h => bentPt482_injective h)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have h := char_formula482 χ (bentPt482 (x, y))
  simp only [bentPt482] at h
  show χ (x, y, dot482 x y, 0) = _
  rw [h]
  simp

/-- Pi-type sum of products (`prod_univ_sum`). -/
theorem pi_sum_prod482 {t : ℕ} (f : Fin t → ZMod 2 → ℂ) :
    (∑ x : Fin t → ZMod 2, ∏ i, f i (x i)) = ∏ i, ∑ v : ZMod 2, f i v := by
  rw [← Fintype.piFinset_univ]
  exact (Finset.prod_univ_sum (fun _ => Finset.univ) f).symm

theorem sum_zmod2_482 (f : ZMod 2 → ℂ) :
    (∑ v : ZMod 2, f v) = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by norm_num : (0 : ZMod 2) ≠ 1)]

/-- `rel_W = 1` for span characters (they are `1` on `coordKer ∋ W, B`). -/
theorem rel_eq_one_of_mem_span482 {t : ℕ} {A : Finset (G482 t)} (hA : A.Nonempty)
    (hsub : ∀ a ∈ A, a.2.2.2 = 0) {χ : AddChar (G482 t) ℂ}
    (hχ : χ ∈ spanChars268 (gammaS482 t)) : relCoeff264 A χ = 1 := by
  have hχ1 : ∀ a ∈ A, χ a = 1 := by
    intro a ha
    refine (mem_spanChars268.mp hχ) a ?_
    rw [mem_coordKer]
    intro i
    rw [gammaS482_apply482, hsub a ha]
    simp [par482_apply482]
  rw [relCoeff264_apply442 hA]
  have hAc : ((A.card : ℂ)) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr hA).ne'
  have hsum : (∑ x ∈ A, (starRingEnd ℂ) (χ x)) = (A.card : ℂ) := by
    have h1 : (∑ x ∈ A, (starRingEnd ℂ) (χ x)) = ∑ _x ∈ A, (1 : ℂ) :=
      Finset.sum_congr rfl fun x hx => by rw [hχ1 x hx]; simp
    rw [h1]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  field_simp

/-- **Centred energy vanishes:** `E = 0` (span characters are `1` on `B`). -/
theorem centred482 (t : ℕ) :
    centredEnergy471 (gammaS482 t) (W482 t) (B482 t) = 0 := by
  unfold centredEnergy471
  refine Finset.sum_eq_zero fun χ hχ => ?_
  have hχspan : χ ∈ spanChars268 (gammaS482 t) :=
    (Finset.mem_erase.mp hχ).2
  have hW1 : relCoeff264 (W482 t) χ = 1 := by
    refine rel_eq_one_of_mem_span482 (W482_nonempty t) ?_ hχspan
    intro a ha
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
    rfl
  have hB1 : relCoeff264 (B482 t) χ = 1 := by
    refine rel_eq_one_of_mem_span482 (B482_nonempty t) ?_ hχspan
    intro a ha
    exact (mem_B482.mp ha)
  rw [hW1, hB1]
  simp

/-- **Walsh bound:** every out-of-span character has
`‖rel_W χ‖ ≤ 2^{-t}`.  Proof: with `α_i, β_i, c` the basis values,
out-of-span means `(α,β,c) ≠ (1,1,1)`.  If `c=1` the graph sum
factors and vanishes.  If `c=-1` the `y`-sum forces a single `x`,
giving `|sum| = 2^t` (the bent Walsh value). -/
theorem out_bound482 {t : ℕ} {χ : AddChar (G482 t) ℂ}
    (hχ : χ ∉ spanChars268 (gammaS482 t)) :
    ‖relCoeff264 (W482 t) χ‖ ≤ ((2 : ℝ) ^ t)⁻¹ := by
  classical
  -- Basis values are `±1`.
  have hα : ∀ i, χ (bx482 i) = 1 ∨ χ (bx482 i) = -1 :=
    fun i => char_pm482 χ _
  have hβ : ∀ i, χ (by482 i) = 1 ∨ χ (by482 i) = -1 :=
    fun i => char_pm482 χ _
  have hc : χ bz482 = 1 ∨ χ bz482 = -1 := char_pm482 χ _
  have hαnorm : ∀ i, ‖χ (bx482 i)‖ = 1 := by
    intro i
    rcases hα i with h | h <;> rw [h] <;> simp
  -- The character sum over `W`, with `conj` removed.
  have hSconj : (∑ w ∈ W482 t, (starRingEnd ℂ) (χ w)) = ∑ w ∈ W482 t, χ w :=
    Finset.sum_congr rfl fun w _ => conj_char482 χ w
  have hrel : relCoeff264 (W482 t) χ =
      (((W482 t).card : ℂ))⁻¹ * (∑ w ∈ W482 t, χ w) := by
    rw [relCoeff264_apply442 (W482_nonempty t), hSconj]
  -- `x`- and `y`-coordinate sums in the `c = 1` case.
  have hsumx : (∑ x : Fin t → ZMod 2, ∏ i, (χ (bx482 i)) ^ (x i).val) =
      ∏ i, (1 + χ (bx482 i)) := by
    exact (pi_sum_prod482 (fun i v => (χ (bx482 i)) ^ v.val)).trans
      (Finset.prod_congr rfl fun i _ => by
        rw [sum_zmod2_482]
        simp [val_one482])
  have hsumy : (∑ y : Fin t → ZMod 2, ∏ i, (χ (by482 i)) ^ (y i).val) =
      ∏ i, (1 + χ (by482 i)) := by
    exact (pi_sum_prod482 (fun i v => (χ (by482 i)) ^ v.val)).trans
      (Finset.prod_congr rfl fun i _ => by
        rw [sum_zmod2_482]
        simp [val_one482])
  rcases hc with hc1 | hc1
  · -- Case `c = 1`: sum is `0` unless `χ ∈ span` (excluded).
    have hS : (∑ w ∈ W482 t, χ w) = 0 := by
      rw [sum_W482]
      have hterm : ∀ x y : Fin t → ZMod 2,
          (∏ i, (χ (bx482 i)) ^ (x i).val) *
              (∏ i, (χ (by482 i)) ^ (y i).val) *
              (χ bz482) ^ (dot482 x y).val =
            (∏ i, (χ (bx482 i)) ^ (x i).val) *
              (∏ i, (χ (by482 i)) ^ (y i).val) := by
        intro x y
        rw [hc1]
        simp
      rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl fun y _ => hterm x y),
        ← Finset.sum_mul_sum]
      by_cases hαall : ∀ i, χ (bx482 i) = 1
      · by_cases hβall : ∀ i, χ (by482 i) = 1
        · exfalso
          refine hχ ?_
          rw [mem_spanChars268]
          rintro ⟨x, y, z, s⟩ hy
          have hs0 : s = 0 := by
            have h1 := (mem_coordKer.mp hy) 0
            rw [gammaS482_apply482] at h1
            exact par482_eq_one_iff482.mp h1
          rw [char_formula482]
          simp [hs0, hc1, hαall, hβall]
        · push_neg at hβall
          obtain ⟨i, hi⟩ := hβall
          have hi' : χ (by482 i) = -1 := (hβ i).resolve_left hi
          rw [hsumy, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi']; norm_num),
            mul_zero]
      · push_neg at hαall
        obtain ⟨i, hi⟩ := hαall
        have hi' : χ (bx482 i) = -1 := (hα i).resolve_left hi
        rw [hsumx, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi']; norm_num),
          zero_mul]
    rw [hrel, hS]
    simp [inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) t)]
  · -- Case `c = -1`: bent Walsh value `2^t`.
    have hcpar : ∀ x y : Fin t → ZMod 2,
        (χ bz482) ^ (dot482 x y).val = par482 (dot482 x y) := by
      intro x y
      rw [par482_apply482, hc1]
    have hpar : ∀ x y : Fin t → ZMod 2,
        par482 (dot482 x y) = ∏ i, par482 (x i * y i) := by
      intro x y
      unfold dot482
      exact char_sum482 par482 Finset.univ (fun i => x i * y i)
    have hinner : ∀ x : Fin t → ZMod 2,
        (∑ y : Fin t → ZMod 2,
          (∏ i, (χ (by482 i)) ^ (y i).val) * (χ bz482) ^ (dot482 x y).val) =
          ∏ i, (1 + χ (by482 i) * (χ bz482) ^ (x i).val) := by
      intro x
      have hterm : ∀ y : Fin t → ZMod 2,
          (∏ i, (χ (by482 i)) ^ (y i).val) * (χ bz482) ^ (dot482 x y).val =
            ∏ i, ((χ (by482 i)) ^ (y i).val * par482 (x i * y i)) := by
        intro y
        rw [hcpar x y, hpar x y, Finset.prod_mul_distrib]
      rw [Finset.sum_congr rfl (fun y _ => hterm y)]
      exact (pi_sum_prod482
        (fun i v => (χ (by482 i)) ^ v.val * par482 (x i * v))).trans
        (Finset.prod_congr rfl fun i _ => by
          rw [sum_zmod2_482]
          have hv0 : ((0 : ZMod 2).val) = 0 := rfl
          have hp0 : par482 (x i * 0) = 1 := by simp [par482_apply482]
          have hp1 : par482 (x i * 1) = (χ bz482) ^ (x i).val := by
            rw [mul_one, par482_apply482, hc1]
          rw [hv0, hp0, hp1]
          simp [val_one482])
    have hS : (∑ w ∈ W482 t, χ w) =
        ∑ x : Fin t → ZMod 2,
          (∏ i, (χ (bx482 i)) ^ (x i).val) *
            ∏ i, (1 + χ (by482 i) * (χ bz482) ^ (x i).val) := by
      rw [sum_W482]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hinner x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    -- Single contributing `x`.
    set x0 : Fin t → ZMod 2 := fun i => if χ (by482 i) = -1 then 1 else 0 with hx0def
    have hfactor0 : ∀ i, (1 : ℂ) + χ (by482 i) * (χ bz482) ^ (x0 i).val = 2 := by
      intro i
      rcases hβ i with h | h
      · have hx0 : x0 i = 0 := by
          rw [hx0def]
          simp only []
          rw [if_neg (by rw [h]; norm_num : ¬ χ (by482 i) = -1)]
        rw [hx0, h]
        simp only [show ((0 : ZMod 2).val) = 0 from rfl, pow_zero, mul_one]
        norm_num
      · have hx0 : x0 i = 1 := by
          rw [hx0def]
          simp only []
          rw [if_pos h]
        rw [hx0, h, hc1, val_one482]
        norm_num
    have hSval : (∑ w ∈ W482 t, χ w) =
        (∏ i, (χ (bx482 i)) ^ (x0 i).val) * (2 : ℂ) ^ t := by
      rw [hS, Finset.sum_eq_single x0]
      · have hprod : (∏ i, ((1 : ℂ) + χ (by482 i) * (χ bz482) ^ (x0 i).val)) =
            (2 : ℂ) ^ t := by
          have hprod2 : (∏ i, ((1 : ℂ) + χ (by482 i) * (χ bz482) ^ (x0 i).val)) =
              ∏ _i : Fin t, (2 : ℂ) :=
            Finset.prod_congr rfl fun i _ => hfactor0 i
          rw [hprod2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hprod]
      · intro x _ hxne
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hxne
        have hfac : (1 : ℂ) + χ (by482 i) * (χ bz482) ^ (x i).val = 0 := by
          rcases hβ i with h | h
          · have hx0 : x0 i = 0 := by
              rw [hx0def]
              simp only []
              rw [if_neg (by rw [h]; norm_num : ¬ χ (by482 i) = -1)]
            have hxi : x i = 1 := by
              rcases zmod2_cases482 (x i) with h0 | h1
              · exfalso
                exact hi (by rw [h0, hx0])
              · exact h1
            rw [h, hxi, val_one482, hc1]
            norm_num
          · have hx0 : x0 i = 1 := by
              rw [hx0def]
              simp only []
              rw [if_pos h]
            have hxi : x i = 0 := by
              rcases zmod2_cases482 (x i) with h0 | h1
              · exact h0
              · exfalso
                exact hi (by rw [h1, hx0])
            rw [h, hxi]
            simp
        have hprod0 : (∏ j, ((1 : ℂ) + χ (by482 j) * (χ bz482) ^ (x j).val)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) hfac
        rw [hprod0, mul_zero]
      · simp
    have hnormS : ‖∑ w ∈ W482 t, χ w‖ = (2 : ℝ) ^ t := by
      rw [hSval, norm_mul]
      have hA : ‖∏ i, (χ (bx482 i)) ^ (x0 i).val‖ = 1 := by
        rw [norm_prod]
        simp [norm_pow, hαnorm]
      rw [hA, norm_pow]
      have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2n, one_mul]
    rw [hrel, norm_mul, hnormS, card_W482]
    have hcardn : ‖(((2 ^ (2 * t) : ℕ) : ℂ))⁻¹‖ = ((2 : ℝ) ^ (2 * t))⁻¹ := by
      simp
    rw [hcardn]
    have h22 : (2 : ℝ) ^ (2 * t) = (2 : ℝ) ^ t * (2 : ℝ) ^ t := by
      rw [← pow_add]
      congr 1
      ring
    rw [h22]
    field_simp
    exact le_refl 1

/-! ## §5. Impossibility of the improved bound; CS sharpness -/

/-- **Family specification:** every listed trim input holds, with
`Δ = 1/2`, `α_B = γ_W = α_{X'} = 1/2`, centred energy `0`. -/
theorem family482_spec (t : ℕ) :
    W482 t ⊆ B482 t ∧ T482 t ⊆ W482 t ∧
    discNorm442 (B482 t) (W482 t) (X482 t) (T482 t) = 0 ∧
    rowMean460 (B482 t) (W482 t) (X482 t) 0 = 0 ∧
    (∀ x ∈ T482 t, rowMean460 (B482 t) (W482 t) (X482 t) x < 1 - 1 / 2) ∧
    centredEnergy471 (gammaS482 t) (W482 t) (B482 t) = 0 ∧
    ((B482 t).card : ℝ) / (Fintype.card (G482 t) : ℝ) = 1 / 2 ∧
    ((W482 t).card : ℝ) / ((B482 t).card : ℝ) = 1 / 2 ∧
    ((X482 t).card : ℝ) / ((B482 t).card : ℝ) = 1 / 2 ∧
    ((T482 t).card : ℝ) = ((2 : ℝ) ^ (2 * t))⁻¹ * ((W482 t).card : ℝ) ∧
    |discNorm442 (B482 t) (W482 t) (X482 t) (T482 t) -
      ((B482 t).card : ℝ) / (Fintype.card (G482 t) : ℝ)| = 1 / 2 := by
  refine ⟨W482_subset_B482 t, T482_subset_W482 t, disc482 t, row482 t, ?_,
    centred482 t, alphaB482 t, gammaW482 t, alphaX482 t, card_ratio482 t,
    deviation482 t⟩
  intro x hx
  have hx0 : x = 0 := by
    unfold T482 at hx
    exact Finset.mem_singleton.mp hx
  rw [hx0, row482 t]
  norm_num

/-- **CS saturation (out-of-span):** `M_out² ≤ 16·Δ²α_{X'}δ_T` on
the family, matching the CS lower bound up to the constant `16`.
Hence no exponent improvement in `δ_T` (scaled: `α_B²δ_T`) is
possible under (i)–(iii). -/
theorem cs_saturation482 {t : ℕ} {χ : AddChar (G482 t) ℂ}
    (hχ : χ ∉ spanChars268 (gammaS482 t)) :
    ‖relCoeff264 (W482 t) χ‖ ^ 2 ≤
      16 * ((1 / 2) ^ 2 *
        (((X482 t).card : ℝ) / ((B482 t).card : ℝ)) *
        (((T482 t).card : ℝ) / ((B482 t).card : ℝ))) := by
  have h1 : ‖relCoeff264 (W482 t) χ‖ ^ 2 ≤ (((2 : ℝ) ^ t)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (out_bound482 hχ) 2
  rw [alphaX482 t, deltaT482 t]
  have e1 : (((2 : ℝ) ^ t)⁻¹) ^ 2 = ((2 : ℝ) ^ (2 * t))⁻¹ := by
    rw [inv_pow, ← pow_mul, mul_comm t 2]
  have e2 : (16 : ℝ) * ((1 / 2) ^ 2 * (1 / 2) *
      ((2 : ℝ) ^ (2 * t + 1))⁻¹) = ((2 : ℝ) ^ (2 * t))⁻¹ := by
    have hne : ((2 : ℝ) ^ (2 * t)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hpow : (2 : ℝ) ^ (2 * t + 1) = (2 : ℝ) ^ (2 * t) * 2 := pow_succ _ _
    rw [hpow, mul_inv]
    field_simp [hne]
    norm_num
  exact le_trans h1 (le_of_eq (e1.trans e2.symm))

/-- **Main impossibility:** for every `c > 0` and every exponent
`e : ℕ`, some family member (satisfying all of `family482_spec`)
has every out-of-span `‖rel_W χ‖²` below
`min(1/16, c·Δ²·(α_{X'}/α_W)·α_B^{-e})` with
`Δ=1/2`, `α_{X'}/α_W=1`, `α_B=1/2` substituted
(`c·(1/2)²·2^e`).  So neither the out-of-span branch nor
(simultaneously, `E=0`) the coset branch admits an
`α`-independent (`e=0`) — or any `α_B^e` — improvement over CS
from (i)–(iii). -/
theorem no_improved482 (c : ℝ) (hc : 0 < c) (e : ℕ) :
    ∃ t : ℕ, (∀ χ : AddChar (G482 t) ℂ,
        χ ∉ spanChars268 (gammaS482 t) →
        ‖relCoeff264 (W482 t) χ‖ ^ 2 <
          min (1 / 16) (c * (1 / 2) ^ 2 * (2 : ℝ) ^ e)) ∧
      (W482 t ⊆ B482 t ∧ T482 t ⊆ W482 t ∧
        discNorm442 (B482 t) (W482 t) (X482 t) (T482 t) = 0 ∧
        rowMean460 (B482 t) (W482 t) (X482 t) 0 = 0 ∧
        (∀ x ∈ T482 t, rowMean460 (B482 t) (W482 t) (X482 t) x < 1 - 1 / 2) ∧
        centredEnergy471 (gammaS482 t) (W482 t) (B482 t) = 0 ∧
        ((B482 t).card : ℝ) / (Fintype.card (G482 t) : ℝ) = 1 / 2 ∧
        ((W482 t).card : ℝ) / ((B482 t).card : ℝ) = 1 / 2 ∧
        ((X482 t).card : ℝ) / ((B482 t).card : ℝ) = 1 / 2 ∧
        ((T482 t).card : ℝ) = ((2 : ℝ) ^ (2 * t))⁻¹ * ((W482 t).card : ℝ) ∧
        |discNorm442 (B482 t) (W482 t) (X482 t) (T482 t) -
          ((B482 t).card : ℝ) / (Fintype.card (G482 t) : ℝ)| = 1 / 2) := by
  set R : ℝ := min (1 / 16) (c * (1 / 2) ^ 2 * (2 : ℝ) ^ e) with hRdef
  have hRpos : 0 < R := by
    rw [hRdef]
    refine lt_min (by norm_num) ?_
    positivity
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one hRpos
    (show (1 / 4 : ℝ) < 1 by norm_num)
  refine ⟨t, fun χ hχ => ?_, family482_spec t⟩
  have h1 : ‖relCoeff264 (W482 t) χ‖ ^ 2 ≤ (((2 : ℝ) ^ t)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (out_bound482 hχ) 2
  have h2 : (((2 : ℝ) ^ t)⁻¹) ^ 2 = (1 / 4 : ℝ) ^ t := by
    have e1 : (((2 : ℝ) ^ t)⁻¹) ^ 2 = ((2 : ℝ) ^ (2 * t))⁻¹ := by
      rw [inv_pow, ← pow_mul, mul_comm t 2]
    have e2 : (1 / 4 : ℝ) ^ t = ((2 : ℝ) ^ (2 * t))⁻¹ := by
      rw [div_pow, one_pow, one_div, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
        ← pow_mul]
    rw [e1, e2]
  exact lt_of_le_of_lt h1 (by rw [h2]; exact ht)

/-! ## §6. Ledger arithmetic (Sub481) -/

/-- Scaled CS factorises as `α_B² × (unscaled CS)`. -/
theorem scaled_cs_factor482 {ε αB αX δT : ℝ} :
    (ε * αB) ^ 2 * αX * δT = αB ^ 2 * (ε ^ 2 * αX * δT) := by ring

/-- Hypothetical `e=0` gain (`ε²·δc`, no `α`): `≍ k^{-7}`,
exponent `7 ≤ 13 = e_max` — it would fit, but §5 refutes it. -/
theorem ledger_e0_482 {k : ℕ} (hk : 1 ≤ k) :
    (eps452 k) ^ 2 * deltac452 k =
      (1 / ((9216 : ℝ) ^ 2 * 92160000)) * ((k : ℝ) ^ 7)⁻¹ := by
  rw [eps452_sq_mul_deltac452_eq hk, one_div, mul_inv, one_div]

/-- CS gain floored (`ε²·α·δB`, `α ≥ c·k^{-724}`): `≍ k^{-731}`. -/
theorem ledger_cs482 {k : ℕ} (hk : 1 ≤ k) :
    (eps452 k) ^ 2 * alphaPoly476 k * deltac452 k =
      cGainDelta476 * ((k : ℝ) ^ 731)⁻¹ :=
  gainAlphaDelta476_raw_eq hk

/-- Exponent arithmetic: `7 = 4+3 ≤ 13 < 731 = 4+724+3`. -/
theorem ledger_exponents482 :
    (7 : ℕ) ≤ 13 ∧ (13 : ℕ) < 731 ∧ 4 + 3 = 7 ∧ 4 + 724 + 3 = 731 := by
  norm_num

/-- Cost at exponent `7` fits every budget (Sub481 `fits_pow_le_budget`). -/
theorem ledger_fits7_482 {A C : ℝ} (hA : 0 ≤ A) (hC : 0 < C) :
    ∃ k0 : ℕ, ∀ k ≥ k0,
      A * (k : ℝ) ^ 7 * (H442 k) ^ 3 ≤ C * (k : ℝ) ^ 13 * (H442 k) ^ 9 :=
  fits_pow_le_budget hA hC (by norm_num)

/-- Cost at the CS exponent `731` exceeds every budget eventually
(Sub481 `budget_lt_cost_alphaDelta476`). -/
theorem ledger_cs_fatal482 {C : ℝ} (hC : 0 ≤ C) :
    ∃ k0 : ℕ, ∀ k ≥ k0,
      budget476 C k < stepsScale476 (gainAlphaDelta476 k) k * (H442 k) ^ 2 :=
  budget_lt_cost_alphaDelta476 hC

#print axioms sum_sq_le_sum_row482
#print axioms fluctuation_lower482
#print axioms cs_single482
#print axioms coset_gain482
#print axioms out_bound482
#print axioms centred482
#print axioms cs_saturation482
#print axioms no_improved482
#print axioms ledger_e0_482
#print axioms ledger_cs_fatal482

end

end Erdos787Analytic.Sub487Rowl2
