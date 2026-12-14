import Erdos787Analytic.Sub485Prodcond
import Erdos787Analytic.Sub454Final
import Erdos787Analytic.Sub456OutSpan
import Erdos787Analytic.Sub446Cor
import Erdos787Analytic.Sub449OutSpan

/-!
# Sub484 — α-independent Row gain under the tree-exact sharp η-form: FALSE

Scratch only: `C:\Temp\opencode\sub484_gain.lean` (+ `.md` report).
Namespace `Erdos787Analytic.Sub495Gain`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub484_gain.lean` (retry once). No `sorry`.

## Question

Claim C (tested below as `ProdCond484`): under
* the Sub454 `OutSpanDev452` η-form verbatim (Sub454Final:168-178):
  for `α ≤ |X'|/|B|`, `δB ≤ |T|/|B|`, some
  `η ∈ [0, (εdev/2)·√(αδB)]` with
  `‖inSum452 γ W X' T‖ ≤ η·(|G|/√(|T||X'|))`
  (`inSum452 = inSum448`, the **uncentred** sum over `spanΓ∖{0}`), and
* produced conditions: `W,X',T ⊆ B = Bohr(Γ,ρ)` regular,
  `T ⊆ W`, carrier `|T| ≥ (η₀/k)|W|` (`η₀ = 1/(10000·9216k²)`),
  pointwise row `g(x) < 1 - 1/(9216k²)` on `T`,
  deviation `εdev ≤ |discNorm442 B W X' T − α_B|`
  (`α_B = |B|/|G|`, scaled `εs = εdev/α_B`), out-of-span characters exist,

there is an active `χ` with
`min(1/16, (1/1024)·εs²·(α_{X'}/α_W)) ≤ ‖rel_W χ‖²`
(`α_{X'} = |X'|/|B|`, `α_W = |W|/|B|`, `c = 1/1024`).

## Verdict: C is FALSE (`not_prodCond484`)

Counterexample on `G = ZMod 7 × ZMod 273` (order 1911):
`Γ = {χ₁}` pullback of the standard character of `ZMod 7`,
`ρ = 7/4`, `B = A × ZMod 273` with
`A = {a ∈ ZMod 7 : min(a,7−a) ≤ 2}` (size 5) the Bohr slab
(regular: the dilate interval `[693/400, 707/400]` contains no
`ZMod 7` chord, §3);
`D ⊆ ZMod 273` the Singer `(273,17,1)` perfect difference set
`{23,37,46,74,91,92,95,107,117,148,155,182,184,190,195,214,234}`
(difference counts `17` at `0`, `1` elsewhere, by `decide`, §6);
`W = {0}×D`, `T = {(0,23)}`, `x₀ = 23 ∈ D`,
`X₂ = ZMod 273 ∖ (D − x₀)` (size 256), `X' = A × X₂`.
Exact values (all proved below):
`|B| = 1365`, `α_B = 5/7`, `|W| = 17`, `|X'| = 1280`, `|T| = 1`;
`x₀ + X' ∩ W = ∅` (`X₂` is disjoint from `D − x₀`), so
`discNorm442 = 0`, every row `g(x) = 0 < 1 − 1/9216`,
`εdev = 5/7`, `εs = 1`;
`inSum448 = 2/5` (span terms: `rel_W = rel_T = 1`,
`rel_{X'} = (1/5)Σ_{a∈A} conj(χ₁a)`, and
`Σ_{χ₁≠0} Σ_{a∈A} χ₁(a) = 2` by dual orthogonality, §5), so the
η-form holds at maximal `α = |X'|/|B|`, `δB = |T|/|B|` with
RHS `= εs/2 = 1/2 ≥ 2/5` (§8; equivalently
`η_needed/η_max = 4/5`);
but every active `χ` (second-factor character `η ≠ 0`) has
`‖rel_W χ‖² = ‖rel_D η‖² = 16/289 < 1/16
 = min(1/16, (1/1024)·1²·(1280/17))` (§6).
Hence no active `χ` satisfies C, although OutSpanDev452's η-form
and every produced condition hold.

The prescribed product-kernel Paley family
(`B = {0}×ZMod q`, `W,X',T ⊆ B`) cannot do this: there
`inSum = p−1` for *every* such datum (Sub491 `inSum482_general`),
while the row condition forces `discNorm < 1`, hence
`εs < p−1 < 2|inSum|` — η-form fails by a factor `> 2`
(Python search, `.md` report §2).  The slab escapes because
span characters are *not* trivial on `B` (only on `coordKer`),
so `rel_{X'}` on the span is the Dirichlet kernel of `A`, whose
nontrivial sum is `1/τ − 1 = 2/5`, not `|span|−1 = 6`.
Caveat (scope): this uses OutSpanDev452's own α-quantification
(`α ≤ |X'|/|B|`, Sub454:172) at the maximal α; with a common
α capped by `|W|/|B|` this datum's η-RHS would be `≈0.058 < 2/5`.
The measured out-of-span mass is
`Σ_out |rel_T||rel_X'| ≈ 10.19`, exceeding both sufficient
targets `16√(|W|/|X'|) ≈ 1.84` and `4·|outSum| = 5.6`
(`outSum = −7/5`), so η-form + produced does **not** imply the
Σ_out bound that the α-independent extraction would need
(`.md` §4).
-/

open Erdos787Analytic
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub300RelTransfer
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub444Assembly
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub449OutSpan
open Erdos787Analytic.Sub454Final
open Erdos787Analytic.Sub456OutSpan
open Erdos787Analytic.Sub462Final
open Erdos787Analytic.Sub485Prodcond

namespace Erdos787Analytic.Sub495Gain

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. Claim C under OutSpanDev452 η-form + produced conditions -/

/-- **Claim C (tested):** OutSpanDev452 η-form (verbatim quantifier
shape of Sub454Final:168-178, `inSum452` uncentred) plus the
produced conditions (regular Bohr, subsets, `T ⊆ W`, carrier at
`k`, pointwise rows `< 1 − 1/(9216k²)`, absolute deviation
`εdev ≤ |discNorm442 − α_B|`, scaled `εs = εdev/α_B`) imply an
active `χ` with the α-independent bound
`min(1/16, (1/1024)·εs²·(α_{X'}/α_W)) ≤ ‖rel_W χ‖²`. -/
def ProdCond484 : Prop :=
  ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ εdev εs α δB : ℝ} {k : ℕ},
    1 ≤ k → 0 < ρ → ρ ≤ 2 →
    IsRegularBohr (Finset.univ.image γ) ρ →
    0 < ((Finset.univ.image γ).card : ℝ) →
    ∀ {W X' T : Finset G}, W.Nonempty → X'.Nonempty → T.Nonempty →
    W ⊆ bohrSet (Finset.univ.image γ) ρ →
    X' ⊆ bohrSet (Finset.univ.image γ) ρ →
    T ⊆ bohrSet (Finset.univ.image γ) ρ →
    T ⊆ W →
    ((1 / (10000 * (9216 * (k : ℝ) ^ 2))) / (k : ℝ)) * (W.card : ℝ) ≤
      (T.card : ℝ) →
    (∀ x ∈ T,
      (∑ y ∈ X', if x + y ∈ W then
        (((W.card : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))⁻¹) else 0) /
        ((X'.card : ℝ)) < 1 - 1 / (9216 * (k : ℝ) ^ 2)) →
    0 < εdev → 0 < α → 0 < δB →
    α ≤ (X'.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) →
    δB ≤ (T.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) →
    εs = εdev / (((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
      (Fintype.card G : ℝ)) →
    (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty →
    εdev ≤ |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) / (Fintype.card G : ℝ)| →
    (∃ η : ℝ, 0 ≤ η ∧ η ≤ (εdev / 2) * Real.sqrt (α * δB) ∧
      ‖inSum452 γ W X' T‖ ≤
        η * ((Fintype.card G : ℝ) / Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)))) →
    ∃ χ : AddChar G ℂ,
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧
      min (1 / 16)
        ((1 / 1024) * εs ^ 2 *
          (((X'.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) /
            ((W.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)))) ≤
        ‖relCoeff264 W χ‖ ^ 2

/-! ## §2. The counterexample group and sets -/

/-- The exponent product group `ZMod 7 × ZMod 273` (order 1911). -/
abbrev G484 : Type := ZMod 7 × ZMod 273

/-- Primitive 7th root `exp(2πi/7)`. -/
noncomputable def zeta7_484 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)

theorem zeta7_484_prim : IsPrimitiveRoot zeta7_484 7 :=
  Complex.isPrimitiveRoot_exp 7 (by norm_num)

/-- Primitive 273rd root `exp(2πi/273)`. -/
noncomputable def zeta273_484 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 273)

theorem zeta273_484_prim : IsPrimitiveRoot zeta273_484 273 :=
  Complex.isPrimitiveRoot_exp 273 (by norm_num)

/-- The standard character of `ZMod 7` at `zeta7`. -/
noncomputable def psi7_484 : AddChar (ZMod 7) ℂ :=
  AddChar.zmodChar 7 zeta7_484_prim.pow_eq_one

theorem psi7_484_apply (a : ZMod 7) :
    psi7_484 a = zeta7_484 ^ a.val :=
  AddChar.zmodChar_apply _ a

/-- The standard character of `ZMod 273` at `zeta273`. -/
noncomputable def psi273_484 : AddChar (ZMod 273) ℂ :=
  AddChar.zmodChar 273 zeta273_484_prim.pow_eq_one

theorem psi273_484_apply (a : ZMod 273) :
    psi273_484 a = zeta273_484 ^ a.val :=
  AddChar.zmodChar_apply _ a

theorem psi7_484_eq_one_iff {p : ZMod 7} : psi7_484 p = 1 ↔ p = 0 := by
  rw [psi7_484_apply, zeta7_484_prim.pow_eq_one_iff_dvd]
  constructor
  · intro h
    have hv : p.val < 7 := ZMod.val_lt p
    have hv0 : p.val = 0 := by omega
    exact ZMod.val_injective 7 (by rw [hv0]; simp)
  · intro hp
    rw [hp]; simp

/-- Pullback of a `ZMod 7` character along the first projection. -/
noncomputable def fstChar484 (χ : AddChar (ZMod 7) ℂ) :
    AddChar G484 ℂ :=
  χ.compAddMonoidHom (AddMonoidHom.fst (ZMod 7) (ZMod 273))

theorem fstChar484_apply (χ : AddChar (ZMod 7) ℂ) (p : ZMod 7) (q : ZMod 273) :
    fstChar484 χ (p, q) = χ p := rfl

theorem fstChar484_zero : fstChar484 (0 : AddChar (ZMod 7) ℂ) = 0 := by
  ext x
  obtain ⟨p, q⟩ := x
  simp [fstChar484_apply]

theorem fstChar484_injective : Function.Injective fstChar484 := by
  intro χ1 χ2 h
  ext a
  have h2 := DFunLike.congr_fun h (a, 0)
  simpa [fstChar484_apply] using h2

/-- Pullback of a `ZMod 273` character along the second projection. -/
noncomputable def sndChar484 (χ : AddChar (ZMod 273) ℂ) :
    AddChar G484 ℂ :=
  χ.compAddMonoidHom (AddMonoidHom.snd (ZMod 7) (ZMod 273))

theorem sndChar484_apply (χ : AddChar (ZMod 273) ℂ) (p : ZMod 7) (q : ZMod 273) :
    sndChar484 χ (p, q) = χ q := rfl

/-- The spectral family `Γ`: one character, the `ZMod 7` generator
pulled back to the first factor. -/
noncomputable def gamma484 : Fin 1 → AddChar G484 ℂ :=
  fun _ => fstChar484 psi7_484

theorem gamma484_apply (i : Fin 1) (p : ZMod 7) (q : ZMod 273) :
    gamma484 i (p, q) = psi7_484 p := rfl

theorem image_gamma484 :
    Finset.univ.image gamma484 = {fstChar484 psi7_484} := by
  ext ψ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    rfl
  · rintro rfl
    exact ⟨0, rfl⟩

theorem card_image_gamma484 :
    ((Finset.univ.image gamma484).card : ℝ) = 1 := by
  rw [image_gamma484]; simp

/-- The `ZMod 7` slab `A = {a : min(a,7−a) ≤ 2}` (size 5). -/
def A484 : Finset (ZMod 7) :=
  Finset.univ.filter (fun u => min u.val (7 - u.val) ≤ 2)

theorem mem_A484_iff {u : ZMod 7} :
    u ∈ A484 ↔ min u.val (7 - u.val) ≤ 2 := by
  simp [A484]

theorem card_A484 : A484.card = 5 := by decide

theorem zero_mem_A484 : (0 : ZMod 7) ∈ A484 := by simp [mem_A484_iff]

/-- The Singer `(273,17,1)` perfect difference set
(`x₀ = 23` is its first element). -/
def D273 : Finset (ZMod 273) :=
  {23, 37, 46, 74, 91, 92, 95, 107, 117, 148, 155, 182, 184, 190, 195, 214, 234}

theorem card_D273 : D273.card = 17 := by decide

theorem D273_nonempty : D273.Nonempty := ⟨23, by decide⟩

theorem mem_D273_23 : (23 : ZMod 273) ∈ D273 := by decide

/-- `X₂ = ZMod 273 ∖ (D − 23)` (size 256): disjoint from `D − x₀`. -/
def X2_484 : Finset (ZMod 273) :=
  Finset.univ \ D273.image (fun d => d - 23)

theorem card_image_sub23 : (D273.image (fun d : ZMod 273 => d - 23)).card = 17 := by
  rw [Finset.card_image_of_injective]
  · exact card_D273
  · intro a b h
    have h2 := congrArg (· + (23 : ZMod 273)) h
    simpa using h2

theorem card_X2_484 : X2_484.card = 256 := by
  unfold X2_484
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card 273,
    card_image_sub23]

/-- The Bohr slab `B = A × ZMod 273` (size 1365). -/
def B484 : Finset G484 := A484 ×ˢ Finset.univ

/-- `W = {0} × D`. -/
def W484 : Finset G484 := {0} ×ˢ D273

/-- `X' = A × X₂`. -/
def X484 : Finset G484 := A484 ×ˢ X2_484

/-- `T = {(0,23)}`. -/
def T484 : Finset G484 := {0} ×ˢ {(23 : ZMod 273)}

theorem T484_eq : T484 = {(0, (23 : ZMod 273))} := by
  ext x
  obtain ⟨p, q⟩ := x
  simp [T484, Prod.ext_iff]

theorem card_B484 : B484.card = 1365 := by
  simp [B484, Finset.card_product, card_A484, ZMod.card 273]

theorem card_W484 : W484.card = 17 := by
  simp [W484, card_D273]

theorem card_X484 : X484.card = 1280 := by
  simp [X484, Finset.card_product, card_A484, card_X2_484]

theorem card_T484 : T484.card = 1 := by
  simp [T484]

theorem card_G484_real : ((Fintype.card G484 : ℝ)) = 1911 := by
  simp [G484, Fintype.card_prod, ZMod.card]

theorem B484_nonempty : B484.Nonempty := ⟨(0, 0), by simp [B484, zero_mem_A484]⟩

theorem W484_nonempty : W484.Nonempty := ⟨(0, 23), by simp [W484, mem_D273_23]⟩

theorem X484_nonempty : X484.Nonempty := ⟨(0, 1), by decide⟩

theorem T484_nonempty : T484.Nonempty := ⟨(0, 23), by simp [T484]⟩

theorem W484_subset_B484 : W484 ⊆ B484 := by
  intro x hx
  obtain ⟨p, q⟩ := x
  simp only [W484, Finset.mem_product, Finset.mem_singleton] at hx
  simp [B484, hx.1, zero_mem_A484]

theorem X484_subset_B484 : X484 ⊆ B484 := by
  intro x hx
  obtain ⟨p, q⟩ := x
  simp only [X484, Finset.mem_product] at hx
  simp only [B484, Finset.mem_product, Finset.mem_univ, and_true]
  exact hx.1

theorem T484_subset_W484 : T484 ⊆ W484 := by
  intro x hx
  rw [T484_eq] at hx
  simp only [Finset.mem_singleton] at hx
  rw [hx]
  simp [W484, mem_D273_23]

/-! ## §3. `ZMod 7` chords, the Bohr slab, regularity -/

theorem norm_exp_sub_one_sq484 (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 2 - 2 * Real.cos θ := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.one_re, Complex.one_im]
  have h := Real.cos_sq_add_sin_sq θ
  linear_combination h

theorem norm_psi7_484_eq (p : ZMod 7) :
    ‖psi7_484 p - 1‖ =
      2 * Real.sin (Real.pi * ((min p.val (7 - p.val) : ℕ) : ℝ) / 7) := by
  set v := p.val with hvdef
  have hv : v < 7 := ZMod.val_lt p
  have hexp : psi7_484 p =
      Complex.exp (((2 * Real.pi * (v : ℝ) / 7 : ℝ) : ℂ) * Complex.I) := by
    rw [psi7_484_apply, zeta7_484]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsq1 : ‖psi7_484 p - 1‖ ^ 2 =
      2 - 2 * Real.cos (2 * Real.pi * (v : ℝ) / 7) := by
    rw [hexp]
    exact norm_exp_sub_one_sq484 _
  have hsq2 : (2 : ℝ) - 2 * Real.cos (2 * Real.pi * (v : ℝ) / 7) =
      (2 * Real.sin (Real.pi * ((min v (7 - v) : ℕ) : ℝ) / 7)) ^ 2 := by
    have harg : (2 * Real.pi * (v : ℝ) / 7) = 2 * (Real.pi * (v : ℝ) / 7) := by ring
    rw [harg, Real.cos_two_mul]
    by_cases hv2 : v ≤ 3
    · have hmin : min v (7 - v) = v := by omega
      rw [hmin]
      linear_combination -4 * Real.cos_sq_add_sin_sq (Real.pi * (v : ℝ) / 7)
    · have hv7 : v ≤ 7 := by omega
      have hmin : min v (7 - v) = 7 - v := by omega
      have hcast : (((7 - v : ℕ)) : ℝ) = 7 - (v : ℝ) := by
        rw [Nat.cast_sub hv7]; simp
      have hsin : Real.sin (Real.pi * (v : ℝ) / 7) =
          Real.sin (Real.pi * (((7 - v : ℕ)) : ℝ) / 7) := by
        have hpi : Real.pi * (v : ℝ) / 7 =
            Real.pi - Real.pi * (((7 - v : ℕ)) : ℝ) / 7 := by
          rw [hcast]; ring
        rw [hpi, Real.sin_pi_sub]
      rw [hmin, ← hsin]
      linear_combination -4 * Real.cos_sq_add_sin_sq (Real.pi * (v : ℝ) / 7)
  have hsin_nonneg :
      0 ≤ Real.sin (Real.pi * ((min v (7 - v) : ℕ) : ℝ) / 7) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · have h2 : ((min v (7 - v) : ℕ) : ℝ) ≤ 3 := by
        have hd3 : min v (7 - v) ≤ 3 := by omega
        exact_mod_cast hd3
      have hmul : Real.pi * ((min v (7 - v) : ℕ) : ℝ) ≤ Real.pi * 3 :=
        mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
      linarith [hmul, Real.pi_pos]
  have habs := (sq_eq_sq_iff_abs_eq_abs _ _).mp (hsq1.trans hsq2)
  rwa [abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (by linarith [hsin_nonneg])] at habs

theorem sqrt3_le_693_400 : Real.sqrt 3 ≤ 693 / 400 := by
  calc Real.sqrt 3 ≤ Real.sqrt (((693 / 400 : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt (by norm_num)
    _ = 693 / 400 := Real.sqrt_sq (by norm_num)

theorem norm_psi7_484_le_of_min_le_two {p : ZMod 7}
    (h : min p.val (7 - p.val) ≤ 2) :
    ‖psi7_484 p - 1‖ ≤ 693 / 400 := by
  rw [norm_psi7_484_eq]
  have hd2R : ((min p.val (7 - p.val) : ℕ) : ℝ) ≤ 2 := by exact_mod_cast h
  have hθ0 : -(Real.pi / 2) ≤ Real.pi * ((min p.val (7 - p.val) : ℕ) : ℝ) / 7 := by
    have hnn : 0 ≤ Real.pi * ((min p.val (7 - p.val) : ℕ) : ℝ) / 7 := by positivity
    linarith [hnn, Real.pi_pos]
  have hθle : Real.pi * ((min p.val (7 - p.val) : ℕ) : ℝ) / 7 ≤ Real.pi / 3 := by
    have hmul : Real.pi * ((min p.val (7 - p.val) : ℕ) : ℝ) ≤ Real.pi * 2 :=
      mul_le_mul_of_nonneg_left hd2R Real.pi_pos.le
    linarith [hmul, Real.pi_pos]
  have hsin : Real.sin (Real.pi * ((min p.val (7 - p.val) : ℕ) : ℝ) / 7) ≤
      Real.sin (Real.pi / 3) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two hθ0 (by linarith [Real.pi_pos]) hθle
  rw [Real.sin_pi_div_three] at hsin
  have h2 : 2 * Real.sin (Real.pi * ((min p.val (7 - p.val) : ℕ) : ℝ) / 7) ≤
      Real.sqrt 3 := by linarith [hsin]
  exact le_trans h2 sqrt3_le_693_400

theorem norm_psi7_484_gt_of_min_eq_three {p : ZMod 7}
    (h : min p.val (7 - p.val) = 3) :
    (707 : ℝ) / 400 < ‖psi7_484 p - 1‖ := by
  rw [norm_psi7_484_eq, h]
  have hcast : (((3 : ℕ)) : ℝ) = 3 := by norm_num
  rw [hcast]
  have hsin_eq : Real.sin (Real.pi * 3 / 7) = Real.cos (Real.pi / 14) := by
    have e : Real.pi / 2 - Real.pi / 14 = Real.pi * 3 / 7 := by ring
    rw [← e, Real.sin_pi_div_two_sub]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 14)
  have hpi14 : Real.pi / 14 ≤ 9 / 40 := by linarith [Real.pi_lt_d2]
  have hsq : (Real.pi / 14) ^ 2 ≤ (9 / 40 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hpi14 2
  have hcoslb : (707 : ℝ) / 800 < Real.cos (Real.pi / 14) := by
    have h81 : (Real.pi / 14) ^ 2 / 2 ≤ 81 / 3200 := by
      have := hsq
      norm_num at this ⊢
      linarith [this]
    linarith [hcos, h81]
  rw [hsin_eq]
  linarith [hcoslb]

theorem min_eq_three_of_notMem_A484 {p : ZMod 7} (hp : p ∉ A484) :
    min p.val (7 - p.val) = 3 := by
  have hv : p.val < 7 := ZMod.val_lt p
  have hle3 : min p.val (7 - p.val) ≤ 3 := by omega
  have hgt2 : 2 < min p.val (7 - p.val) := by
    by_contra hle
    push_neg at hle
    exact hp (mem_A484_iff.mpr hle)
  omega

/-- **Bohr slab:** at every radius in `[693/400, 707/400]`
(in particular `7/4` and its `1%` dilates) the Bohr set is
exactly `B484 = A × ZMod 273`. -/
theorem bohr484_eq {r : ℝ} (hr0 : 693 / 400 ≤ r) (hr1 : r ≤ 707 / 400) :
    bohrSet (Finset.univ.image gamma484) r = B484 := by
  ext x
  obtain ⟨p, q⟩ := x
  rw [mem_bohrSet, image_gamma484]
  simp only [Finset.mem_singleton, forall_eq]
  constructor
  · intro h
    simp only [fstChar484_apply] at h
    have hpA : p ∈ A484 := by
      by_contra hpnot
      have hgt := norm_psi7_484_gt_of_min_eq_three (min_eq_three_of_notMem_A484 hpnot)
      linarith [h, hgt, hr1]
    simp [B484, hpA]
  · intro h
    have hpA : p ∈ A484 := by
      simp only [B484, Finset.mem_product, Finset.mem_univ, and_true] at h
      exact h
    rw [fstChar484_apply]
    have hle := norm_psi7_484_le_of_min_le_two (mem_A484_iff.mp hpA)
    linarith [hle, hr0]

theorem bohr484_74 :
    bohrSet (Finset.univ.image gamma484) (7 / 4) = B484 :=
  bohr484_eq (by norm_num) (by norm_num)

theorem regular484 : IsRegularBohr (Finset.univ.image gamma484) (7 / 4) := by
  intro δ hδ0 hδle
  rw [card_image_gamma484] at hδle
  have hδ100 : δ ≤ 1 / 100 := by
    have h1 : (100 : ℝ) * 1 = 100 := by norm_num
    rw [h1] at hδle
    exact hδle
  have e1 : (693 : ℝ) / 400 ≤ (1 - δ) * (7 / 4) := by linarith [hδ100]
  have e2 : (1 + δ) * (7 / 4) ≤ (707 : ℝ) / 400 := by linarith [hδ100]
  have e1u : (1 - δ) * (7 / 4) ≤ (707 : ℝ) / 400 := by linarith [hδ0]
  have e2l : (693 : ℝ) / 400 ≤ (1 + δ) * (7 / 4) := by linarith [hδ0]
  rw [card_image_gamma484, bohr484_eq e1 e1u, bohr484_eq e2l e2,
    bohr484_74, card_B484]
  constructor <;> nlinarith [hδ0]

/-! ## §4. Coordinate kernel, span, out-of-span witness -/

/-- The coordinate kernel is the fibre `{0} × ZMod 273`. -/
def K484 : Finset G484 := {0} ×ˢ Finset.univ

theorem coordKer484_eq : coordKer gamma484 = K484 := by
  ext x
  obtain ⟨p, q⟩ := x
  rw [mem_coordKer]
  simp only [K484, Finset.mem_product, Finset.mem_singleton,
    Finset.mem_univ, and_true]
  constructor
  · intro h
    have h0 := h 0
    rw [gamma484_apply] at h0
    exact psi7_484_eq_one_iff.mp h0
  · intro hp i
    rw [gamma484_apply, hp]
    simp

theorem mem_coordKer484_iff {p : ZMod 7} {q : ZMod 273} :
    (p, q) ∈ coordKer gamma484 ↔ p = 0 := by
  rw [coordKer484_eq]
  simp [K484, eq_comm]

theorem fstChar484_mem_span (χ1 : AddChar (ZMod 7) ℂ) :
    fstChar484 χ1 ∈ spanChars268 gamma484 := by
  rw [mem_spanChars268]
  rintro ⟨p, q⟩ hy
  rw [mem_coordKer484_iff] at hy
  simp [fstChar484_apply, hy]

theorem span484_eq_image :
    spanChars268 gamma484 = Finset.univ.image fstChar484 := by
  ext χ
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hχ
    rw [mem_spanChars268] at hχ
    refine ⟨χ.compAddMonoidHom (AddMonoidHom.inl (ZMod 7) (ZMod 273)), ?_⟩
    ext x
    obtain ⟨p, q⟩ := x
    have hdecomp : χ (p, q) = χ (p, 0) * χ (0, q) := by
      have hxy : (p, (0 : ZMod 273)) + ((0 : ZMod 7), q) = (p, q) := by
        simp [Prod.add_def]
      rw [← hxy, AddChar.map_add_eq_mul]
    have h0q : χ ((0 : ZMod 7), q) = 1 := by
      apply hχ
      rw [mem_coordKer484_iff]
    simp only [fstChar484_apply]
    show χ.compAddMonoidHom (AddMonoidHom.inl (ZMod 7) (ZMod 273)) p = χ (p, q)
    rw [hdecomp, h0q, mul_one]
    rfl
  · rintro ⟨χ1, rfl⟩
    exact fstChar484_mem_span χ1

theorem card_span484 : (spanChars268 gamma484).card = 7 := by
  rw [span484_eq_image, Finset.card_image_of_injective _ fstChar484_injective,
    Finset.card_univ, AddChar.card_eq, ZMod.card 7]

theorem sndChar484_notMem_span :
    sndChar484 psi273_484 ∉ spanChars268 gamma484 := by
  intro hmem
  rw [mem_spanChars268] at hmem
  have h1 := hmem (0, 1) (by rw [mem_coordKer484_iff])
  rw [sndChar484_apply, psi273_484_apply] at h1
  rw [ZMod.val_one'' (show (273 : ℕ) ≠ 1 by norm_num)] at h1
  have hdvd : (273 : ℕ) ∣ 1 :=
    (zeta273_484_prim.pow_eq_one_iff_dvd 1).mp h1
  norm_num at hdvd

theorem outspan484_nonempty :
    (Finset.univ.filter
      (fun χ : AddChar G484 ℂ => χ ∉ spanChars268 gamma484)).Nonempty :=
  ⟨sndChar484 psi273_484,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, sndChar484_notMem_span⟩⟩

/-! ## §5. Span relative coefficients and `inSum448 = 2/5` -/

theorem rel_W484_of_fst (χ1 : AddChar (ZMod 7) ℂ) :
    relCoeff264 W484 (fstChar484 χ1) = 1 := by
  rw [relCoeff264_apply442 W484_nonempty, card_W484]
  simp only [W484, Finset.sum_product, Finset.sum_singleton, fstChar484_apply]
  simp [card_D273]

theorem rel_T484_of_fst (χ1 : AddChar (ZMod 7) ℂ) :
    relCoeff264 T484 (fstChar484 χ1) = 1 := by
  rw [relCoeff264_apply442 T484_nonempty, card_T484]
  simp only [T484, Finset.sum_product, Finset.sum_singleton, fstChar484_apply]
  simp

theorem rel_X484_of_fst (χ1 : AddChar (ZMod 7) ℂ) :
    relCoeff264 X484 (fstChar484 χ1) =
      ((5 : ℂ))⁻¹ * ∑ u ∈ A484, (starRingEnd ℂ) (χ1 u) := by
  rw [relCoeff264_apply442 X484_nonempty, card_X484]
  have hsum : (∑ x ∈ X484, (starRingEnd ℂ) (fstChar484 χ1 x)) =
      (256 : ℂ) * ∑ u ∈ A484, (starRingEnd ℂ) (χ1 u) := by
    simp only [X484, Finset.sum_product, fstChar484_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_const, card_X2_484]
    simp [nsmul_eq_mul]
  rw [hsum]
  have hcoef : (((1280 : ℕ) : ℂ))⁻¹ * 256 = ((5 : ℂ))⁻¹ := by norm_num
  calc (((1280 : ℕ) : ℂ))⁻¹ * ((256 : ℂ) * ∑ u ∈ A484, (starRingEnd ℂ) (χ1 u))
      = ((((1280 : ℕ) : ℂ))⁻¹ * 256) * ∑ u ∈ A484, (starRingEnd ℂ) (χ1 u) := by ring
    _ = ((5 : ℂ))⁻¹ * ∑ u ∈ A484, (starRingEnd ℂ) (χ1 u) := by rw [hcoef]

/-- Dual orthogonality on `ZMod 7`: `Σ_χ χ(u) = 0` for `u ≠ 0`
(shift by the primitive character). -/
theorem sum_char7_apply_eq_zero {u : ZMod 7} (hu : u ≠ 0) :
    (∑ χ : AddChar (ZMod 7) ℂ, χ u) = 0 := by
  classical
  have hψ : psi7_484 u ≠ 1 := by
    rw [ne_eq, psi7_484_eq_one_iff]
    exact hu
  set S : ℂ := ∑ χ : AddChar (ZMod 7) ℂ, χ u with hSdef
  have hS : S = psi7_484 u * S := by
    calc S = ∑ χ : AddChar (ZMod 7) ℂ, (psi7_484 + χ) u :=
          (Equiv.sum_comp (Equiv.addLeft psi7_484)
            (fun χ : AddChar (ZMod 7) ℂ => χ u)).symm
      _ = psi7_484 u * S := by
          rw [hSdef, Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [AddChar.add_apply]
  have h2 : (psi7_484 u - 1) * S = 0 := by linear_combination -hS
  rcases mul_eq_zero.mp h2 with h | h
  · exfalso
    apply hψ
    exact sub_eq_zero.mp h
  · exact h

theorem term484_of_fst (χ1 : AddChar (ZMod 7) ℂ) :
    term448 W484 X484 T484 (fstChar484 χ1) =
      ((5 : ℂ))⁻¹ * ∑ u ∈ A484, χ1 u := by
  unfold term448
  rw [rel_T484_of_fst, rel_W484_of_fst, rel_X484_of_fst]
  simp only [one_mul, mul_one, map_mul, map_inv₀, map_sum]
  congr 1
  · simp

/-- **`inSum448 = 2/5`:** reindex the span by `ZMod 7` characters,
swap sums, and use `Σ_{χ≠0} χ(u) = 6` (`u=0`) resp. `−1` (`u≠0`)
over the five elements of `A`: `(6 − 4)/5 = 2/5`. -/
theorem inSum448_484_eq :
    inSum448 gamma484 W484 X484 T484 = ((2 / 5 : ℝ) : ℂ) := by
  classical
  have hinner : ∀ u ∈ A484,
      (∑ χ1 ∈ (Finset.univ.erase (0 : AddChar (ZMod 7) ℂ)), χ1 u) =
        if u = 0 then 6 else -1 := by
    intro u _hu
    by_cases hu0 : u = 0
    · subst hu0
      simp only [if_pos rfl]
      rw [Finset.sum_congr rfl (g := fun _ : AddChar (ZMod 7) ℂ => (1 : ℂ))
        (fun χ1 _ => by simp)]
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, AddChar.card_eq, ZMod.card 7]
      simp
    · simp only [if_neg hu0]
      have hall : (∑ χ1 : AddChar (ZMod 7) ℂ, χ1 u) = 0 :=
        sum_char7_apply_eq_zero hu0
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun χ1 : AddChar (ZMod 7) ℂ => χ1 u) (Finset.mem_univ 0)
      rw [hall] at hsplit
      have hsplit2 : (1 : ℂ) +
          (∑ χ1 ∈ (Finset.univ.erase (0 : AddChar (ZMod 7) ℂ)), χ1 u) = 0 := by
        simpa using hsplit
      linear_combination hsplit2
  have hAsum : (∑ u ∈ A484, (if u = 0 then (6 : ℂ) else -1)) = 2 := by
    have h0A : (0 : ZMod 7) ∈ A484 := zero_mem_A484
    rw [← Finset.add_sum_erase A484 (fun u => if u = 0 then (6 : ℂ) else -1) h0A]
    have herase : (∑ u ∈ A484.erase 0, (if u = 0 then (6 : ℂ) else -1)) = -4 := by
      have hconst : ∀ u ∈ A484.erase 0,
          (if u = 0 then (6 : ℂ) else -1) = -1 := by
        intro u hu
        rw [Finset.mem_erase] at hu
        rw [if_neg hu.1]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem h0A, card_A484]
      simp
    rw [herase]
    norm_num
  unfold inSum448
  rw [span484_eq_image, ← fstChar484_zero,
    ← Finset.image_erase fstChar484_injective Finset.univ 0,
    Finset.sum_image (fun χ1 _ χ2 _ h => fstChar484_injective h)]
  rw [Finset.sum_congr rfl (fun χ1 _ => term484_of_fst χ1),
    ← Finset.mul_sum, Finset.sum_comm,
    Finset.sum_congr rfl hinner, hAsum]
  norm_num

theorem inSum452_484_norm :
    ‖inSum452 gamma484 W484 X484 T484‖ = 2 / 5 := by
  rw [Erdos787Analytic.Sub456OutSpan.inSum452_eq_inSum448455, inSum448_484_eq,
    Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-! ## §6. Singer difference set: `‖rel_D η‖² = 16/289` -/

/-- **Difference counts:** `#{(r,s)∈D² : s−r=d}` is `17` for
`d=0` and `1` otherwise (`ZMod 273`). -/
theorem diffCount273 (d : ZMod 273) :
    ((D273 ×ˢ D273).filter (fun p => p.2 - p.1 = d)).card =
      if d = 0 then 17 else 1 := by
  revert d
  decide

theorem relD273_norm_sq {η : AddChar (ZMod 273) ℂ} (hη : η ≠ 0) :
    ‖relCoeff264 D273 η‖ ^ 2 = 16 / 289 := by
  classical
  set S : ℂ := ∑ r ∈ D273, (starRingEnd ℂ) (η r) with hSdef
  have hrel : relCoeff264 D273 η = ((17 : ℂ))⁻¹ * S := by
    rw [relCoeff264_apply442 D273_nonempty, card_D273]
    rfl
  have hconjS : (starRingEnd ℂ) S = ∑ s ∈ D273, η s := by
    rw [hSdef, map_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp
  have hterm : ∀ r ∈ D273, ∀ s ∈ D273,
      (starRingEnd ℂ) (η r) * η s = η (s - r) := by
    intro r _ s _
    rw [AddChar.map_sub_eq_div, div_eq_inv_mul, AddChar.inv_apply_eq_conj]
  have hprod1 : S * (starRingEnd ℂ) S =
      ∑ p ∈ D273 ×ˢ D273, η (p.2 - p.1) := by
    rw [hSdef, hconjS, Finset.sum_mul_sum]
    rw [← Finset.sum_product']
    apply Finset.sum_congr rfl
    rintro ⟨r, s⟩ hps
    simp only [Finset.mem_product] at hps
    exact hterm r hps.1 s hps.2
  have hprod2 : (∑ p ∈ D273 ×ˢ D273, η (p.2 - p.1)) = 16 := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := D273 ×ˢ D273) (t := (Finset.univ : Finset (ZMod 273)))
      (g := fun p => p.2 - p.1)
      (fun p _ => Finset.mem_univ _)]
    have hinner : ∀ d : ZMod 273,
        (∑ p ∈ (D273 ×ˢ D273).filter (fun p => p.2 - p.1 = d),
          η (p.2 - p.1)) =
          (((if d = 0 then 17 else 1 : ℕ) : ℂ) * η d) := by
      intro d
      have hconst : ∀ p ∈ (D273 ×ˢ D273).filter
          (fun p => p.2 - p.1 = d), η (p.2 - p.1) = η d := by
        intro p hp
        simp only [Finset.mem_filter] at hp
        rw [hp.2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, diffCount273 d]
      by_cases hd : d = 0 <;> simp [hd, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun d _ => hinner d)]
    have hsumη : (∑ d : ZMod 273, η d) = 0 :=
      AddChar.sum_eq_zero_iff_ne_zero.mpr hη
    have herase : (∑ d ∈ (Finset.univ : Finset (ZMod 273)).erase 0, η d) = -1 := by
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod 273)) η
        (Finset.mem_univ 0)
      rw [hsumη] at hsplit
      simp only [AddChar.map_zero_eq_one] at hsplit
      linear_combination hsplit
    rw [← Finset.add_sum_erase (Finset.univ : Finset (ZMod 273))
      (fun d => (((if d = 0 then 17 else 1 : ℕ) : ℂ) * η d)) (Finset.mem_univ 0)]
    have h0 : (((if (0 : ZMod 273) = 0 then 17 else 1 : ℕ) : ℂ) * η 0) = 17 := by
      simp
    have herase2 : (∑ d ∈ (Finset.univ : Finset (ZMod 273)).erase 0,
        (((if d = 0 then 17 else 1 : ℕ) : ℂ) * η d)) =
        ∑ d ∈ (Finset.univ : Finset (ZMod 273)).erase 0, η d := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.mem_erase] at hd
      simp [hd.1]
    rw [h0, herase2, herase]
    norm_num
  have hprod : S * (starRingEnd ℂ) S = 16 := hprod1.trans hprod2
  have hnormSq : Complex.normSq S = 16 := by
    have h : ((Complex.normSq S : ℝ) : ℂ) = 16 := by
      rw [← Complex.mul_conj]
      exact hprod
    exact_mod_cast h
  have hS2 : ‖S‖ ^ 2 = 16 := by
    rw [Complex.sq_norm, hnormSq]
  rw [hrel, norm_mul]
  have h17 : ‖((17 : ℂ))⁻¹‖ = 1 / 17 := by norm_num
  rw [h17, mul_pow, hS2]
  norm_num

/-- Every active `χ` has `‖rel_W χ‖² = 16/289`. -/
theorem norm_rel_W484_sq_of_active {χ : AddChar G484 ℂ}
    (hact : ∃ y ∈ coordKer gamma484, χ y ≠ 1) :
    ‖relCoeff264 W484 χ‖ ^ 2 = 16 / 289 := by
  obtain ⟨⟨p, q⟩, hy, hχne⟩ := hact
  rw [mem_coordKer484_iff] at hy
  subst hy
  set η : AddChar (ZMod 273) ℂ :=
    χ.compAddMonoidHom (AddMonoidHom.inr (ZMod 7) (ZMod 273)) with hηdef
  have hηapply : ∀ r : ZMod 273, η r = χ (0, r) := fun r => rfl
  have hη : η ≠ 0 := by
    intro hη0
    apply hχne
    rw [← hηapply q, hη0]
    simp
  have hrelW : relCoeff264 W484 χ = relCoeff264 D273 η := by
    rw [relCoeff264_apply442 W484_nonempty, relCoeff264_apply442 D273_nonempty,
      card_W484, card_D273]
    congr 1
  rw [hrelW]
  exact relD273_norm_sq hη

/-! ## §7. Zero discrepancy and zero rows -/

theorem notMem_W484_of_add {x : G484} (hx : x ∈ T484) {y : G484}
    (hy : y ∈ X484) : x + y ∉ W484 := by
  rw [T484_eq] at hx
  simp only [Finset.mem_singleton] at hx
  obtain ⟨u, v⟩ := y
  simp only [X484, Finset.mem_product] at hy
  intro hmem
  subst hx
  have hsum : (0, (23 : ZMod 273)) + (u, v) = (u, 23 + v) := by
    simp [Prod.add_def]
  rw [hsum] at hmem
  simp only [W484, Finset.mem_product, Finset.mem_singleton] at hmem
  obtain ⟨hu0, hvD⟩ := hmem
  -- `v ∈ X₂` excludes `D − 23 ∋ 23 + v − 23 = v`
  have hvX2 := hy.2
  rw [X2_484, Finset.mem_sdiff] at hvX2
  apply hvX2.2
  refine Finset.mem_image.mpr ⟨23 + v, hvD, by abel⟩

theorem discNorm484_eq_zero : discNorm442 B484 W484 X484 T484 = 0 := by
  unfold discNorm442
  have hsum : (∑ x ∈ T484, ∑ y ∈ X484,
        if x + y ∈ W484 then ((W484.card : ℝ) / (B484.card : ℝ))⁻¹ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    rw [if_neg (notMem_W484_of_add hx hy)]
  rw [hsum]
  simp

theorem row484_eq_zero {x : G484} (hx : x ∈ T484) :
    (∑ y ∈ X484, if x + y ∈ W484 then
      (((W484.card : ℝ) / (B484.card : ℝ))⁻¹) else 0) /
      ((X484.card : ℝ)) = 0 := by
  have hsum : (∑ y ∈ X484, if x + y ∈ W484 then
        (((W484.card : ℝ) / (B484.card : ℝ))⁻¹) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    rw [if_neg (notMem_W484_of_add hx hy)]
  rw [hsum]
  simp

/-! ## §8. The η-witness and the main refutation -/

/-- The maximal-density η bound at this datum is exactly `εs/2 = 1/2`:
with `η₀ = (εdev/2)·√(αδB)`, `η₀·(|G|/√(|T||X'|)) = 1/2 ≥ 2/5`. -/
theorem eta_rhs484_eq :
    (((5 / 7 : ℝ) / 2) * Real.sqrt ((256 / 273) * (1 / 1365))) *
        ((1911 : ℝ) / Real.sqrt (1 * 1280)) = 1 / 2 := by
  set Y : ℝ := (((5 / 7 : ℝ) / 2) * Real.sqrt ((256 / 273) * (1 / 1365))) *
        ((1911 : ℝ) / Real.sqrt (1 * 1280)) with hYdef
  have hYnn : 0 ≤ Y := by
    rw [hYdef]
    positivity
  have hY2 : Y ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [hYdef, mul_pow, mul_pow,
      div_pow ((5 : ℝ) / 7) 2 2,
      div_pow (1911 : ℝ) (Real.sqrt (1 * 1280)) 2,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ (256 / 273) * (1 / 1365)),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 * 1280)]
    norm_num
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hY2) with h | h
  · exact h
  · exfalso
    linarith [hYnn, h]

/-- **Claim C is false.**  At the §2–§7 datum every hypothesis of
`ProdCond484` holds (regular slab, subsets, `T ⊆ W`, carrier at
`k = 1`, rows `0`, `εdev = 5/7`, `εs = 1`, out-of-span characters,
η-form with `‖inSum452‖ = 2/5 ≤ 1/2`), but every active `χ` has
`‖rel_W χ‖² = 16/289 < 1/16 = min(1/16, (1/1024)·(1280/17))`. -/
theorem not_prodCond484 : ¬ ProdCond484 (G := G484) := by
  intro hClaim
  have hWsub : W484 ⊆ bohrSet (Finset.univ.image gamma484) (7 / 4) := by
    rw [bohr484_74]
    exact W484_subset_B484
  have hXsub : X484 ⊆ bohrSet (Finset.univ.image gamma484) (7 / 4) := by
    rw [bohr484_74]
    exact X484_subset_B484
  have hTsub : T484 ⊆ bohrSet (Finset.univ.image gamma484) (7 / 4) := by
    rw [bohr484_74]
    intro x hx
    exact W484_subset_B484 (T484_subset_W484 hx)
  have hrow : ∀ x ∈ T484,
      (∑ y ∈ X484, if x + y ∈ W484 then
        (((W484.card : ℝ) /
          ((bohrSet (Finset.univ.image gamma484) (7 / 4)).card : ℝ))⁻¹)
        else 0) / ((X484.card : ℝ)) <
        1 - 1 / (9216 * ((1 : ℕ) : ℝ) ^ 2) := by
    intro x hx
    rw [bohr484_74, row484_eq_zero hx]
    norm_num
  have hdev : (5 / 7 : ℝ) ≤
      |discNorm442 (bohrSet (Finset.univ.image gamma484) (7 / 4))
        W484 X484 T484 -
        ((bohrSet (Finset.univ.image gamma484) (7 / 4)).card : ℝ) /
          (Fintype.card G484 : ℝ)| := by
    rw [bohr484_74, discNorm484_eq_zero, card_B484, card_G484_real]
    norm_num
  have heta : ∃ η : ℝ, 0 ≤ η ∧
      η ≤ ((5 / 7 : ℝ) / 2) * Real.sqrt ((256 / 273) * (1 / 1365)) ∧
      ‖inSum452 gamma484 W484 X484 T484‖ ≤
        η * ((Fintype.card G484 : ℝ) /
          Real.sqrt ((T484.card : ℝ) * (X484.card : ℝ))) := by
    refine ⟨((5 / 7 : ℝ) / 2) * Real.sqrt ((256 / 273) * (1 / 1365)),
      by positivity, le_refl _, ?_⟩
    rw [inSum452_484_norm, card_G484_real, card_T484, card_X484]
    push_cast
    rw [eta_rhs484_eq]
    norm_num
  have hαle : (256 / 273 : ℝ) ≤ (X484.card : ℝ) /
      ((bohrSet (Finset.univ.image gamma484) (7 / 4)).card : ℝ) := by
    rw [bohr484_74, card_X484, card_B484]
    norm_num
  have hδle : (1 / 1365 : ℝ) ≤ (T484.card : ℝ) /
      ((bohrSet (Finset.univ.image gamma484) (7 / 4)).card : ℝ) := by
    rw [bohr484_74, card_T484, card_B484]
    norm_num
  have hes : (1 : ℝ) = (5 / 7) /
      (((bohrSet (Finset.univ.image gamma484) (7 / 4)).card : ℝ) /
        (Fintype.card G484 : ℝ)) := by
    rw [bohr484_74, card_B484, card_G484_real]
    norm_num
  obtain ⟨χ, hact, hbound⟩ :=
    hClaim gamma484 (ρ := 7 / 4) (εdev := 5 / 7) (εs := 1)
      (α := 256 / 273) (δB := 1 / 1365) (k := 1) (by norm_num)
      (by norm_num) (by norm_num)
      regular484 (by rw [card_image_gamma484]; norm_num)
      W484_nonempty X484_nonempty T484_nonempty hWsub hXsub hTsub
      T484_subset_W484
      (by rw [card_W484, card_T484]; norm_num) hrow
      (by norm_num) (by norm_num) (by norm_num) hαle hδle hes
      outspan484_nonempty hdev heta
  have hrel2 : ‖relCoeff264 W484 χ‖ ^ 2 = 16 / 289 :=
    norm_rel_W484_sq_of_active hact
  rw [bohr484_74, card_B484, card_W484, card_X484] at hbound
  have hbound16 : (1 / 16 : ℝ) ≤ ‖relCoeff264 W484 χ‖ ^ 2 := by
    have hterm : (1 / 16 : ℝ) ≤ (1 / 1024) * (1 : ℝ) ^ 2 *
        ((((1280 : ℕ) : ℝ) / ((1365 : ℕ) : ℝ)) /
          (((17 : ℕ) : ℝ) / ((1365 : ℕ) : ℝ))) := by norm_num
    rwa [min_eq_left hterm] at hbound
  rw [hrel2] at hbound16
  norm_num at hbound16

end

#print axioms inSum448_484_eq
#print axioms discNorm484_eq_zero
#print axioms relD273_norm_sq
#print axioms norm_rel_W484_sq_of_active
#print axioms eta_rhs484_eq
#print axioms not_prodCond484

end Erdos787Analytic.Sub495Gain
