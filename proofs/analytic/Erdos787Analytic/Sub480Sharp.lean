import Erdos787Analytic.Sub475TauE

/-!
# Sub476 — the `α`-independent Row gain is FALSE even with `inSum448` small

Scratch only: `C:\Temp\opencode\sub476_sharp.lean`.
Namespace `Erdos787Analytic.Sub480Sharp`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub476_sharp.lean` (retry once).
No edits under `proofs/`.  All proofs complete.

## Normalisations (checked in tree)

* `discNorm442 B W X' T = (Σ_{x∈T,y∈X'} [x+y∈W]·(|W|/|B|)⁻¹)/(|T||X'|)`
  (`Sub446Cor.lean:334-337`).
* `scaledDisc455 B W X' T = (|G|/|B|)·discNorm442 B W X' T`
  (`Sub456OutSpan.lean:152-153`), and
  `((scaledDisc455-1:ℝ):ℂ) = inSum448 + outSum448`
  (`Sub456OutSpan.lean:159-163`), the `εs` below is a lower bound for
  `|scaledDisc455-1|`.
* `inSum448 γ W X' T = Σ_{χ∈spanChars268 γ ∖ {0}} term448 W X' T χ`,
  `term448 = conj(rel_Tχ·rel_{X'}χ)·rel_Wχ`
  (`Sub449OutSpan.lean:104-117`).
* `relCoeff264 A χ = (|A|:ℂ)⁻¹ Σ_{x∈A} conj(χx)` for nonempty `A`
  (`Sub446Cor.relCoeff264_apply442`), i.e. on `ZMod N`,
  `rel_A(k) = (1/|A|) Σ_{x∈A} ζ_N^{-kx}`.
* Sub463 (`tauE460`) proves the gain **with** the factor
  `α_{X'}·δB·α_B²/4`; Sub475 disproved the unscaled `TauE460` form
  (no inSum hypothesis, `ZMod 4`).  The question here is the scaled
  `α`-independent form below **plus** `‖inSum448‖ ≤ εs/2`.

## Answer

`AlphaIndependent476` (below, verbatim form) is **false**:
`not_alphaIndependent476`.  Counterexample on
`G = ZMod 5 × ZMod 19` (order 95; cyclic via CRT, i.e. the
`ZMod 95` instance verified numerically in the report):
`Γ = {χ}` the pullback of the standard character of `ZMod 5` to the
first factor, `ρ = 1/2`, `B = Bohr(Γ,ρ) = {0}×ZMod 19`,
`W = X' = {0}×Q`, `T = {(0,0)}` where
`Q = {1,4,5,6,7,9,11,16,17} ⊆ ZMod 19` is the Paley (quadratic-residue)
`(19,9,4)` difference set, `εs = 9`.

Exact values (all proved below): `|B|=19`, `|W|=|X'|=9`, `|T|=1`,
`α_B=1/5`, `α_W=α_{X'}=9/19`, `δB=1/19`;
`discNorm442 = 19/9`, `scaledDisc455 = 95/9`, scaled deviation
`= 86/9 ≥ 9`; `inSum448 = 4 ≤ 9/2` (every span term is `1`, span has
5 characters); for every active `χ`,
`‖rel_W χ‖² = 5/81 < 1/16 = min(1/16, (1/1024)·9²·1)`.
The last equality is `|Σ_{q∈Q} conj(ηq)|² = 5` for every nontrivial
`η` on `ZMod 19`, from the difference-set counts
`#{(r,s)∈Q² : s-r=d} = 9 (d=0), 4 (d≠0)` (`by decide`) and
`Σ_d η(d) = 0`.  Hence no `τE ≤ ‖rel_Wχ‖`, `τE ≤ 1/4` can satisfy
`min(1/16, (1/1024)εs²α_{X'}/α_W) ≤ τE²`, although `εs ≤ |D̃-1|` and
`‖inSum‖ ≤ εs/2` both hold and `B` is regular.  So `inSum`-smallness
alone does not give an `α`-independent (no `α_B²δB`) Row gain; any
produced-data proof must use extra structure (see the `.md` report:
in the instance the out-of-span Cauchy–Schwarz and phase alignment
are both saturated, `Σ_out|rel_T||rel_{X'}| / (|G|/√(|T||X'|))
= 0.7061…`, and every out term has the same magnitude `5/81`).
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
open Erdos787Analytic.Sub457Iter
open Erdos787Analytic.Sub462Final

namespace Erdos787Analytic.Sub480Sharp

noncomputable section

set_option maxHeartbeats 1500000

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. The `α`-independent scaled claim -/

/-- **Scaled `α`-independent Row gain (the claim tested):** for every
regular Bohr datum with scaled deviation `εs ≤ |scaledDisc455 B W X' T - 1|`
and in-span bound `‖inSum448 γ W X' T‖ ≤ εs/2`, there is an active
`χ` and `τE` with `0 < τE ≤ 1/4`, `τE ≤ ‖rel_W χ‖` and
`min (1/16) ((1/1024)·εs²·(α_{X'}/α_W)) ≤ τE²`, where
`α_{X'} = |X'|/|B|`, `α_W = |W|/|B|` are `B`-relative densities.
No `α_B` or `δB` factor appears. -/
def AlphaIndependent476 : Prop :=
  ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ εs : ℝ},
    0 < ρ → ρ ≤ 2 →
    IsRegularBohr (Finset.univ.image γ) ρ →
    0 < ((Finset.univ.image γ).card : ℝ) →
    ∀ {W X' T : Finset G}, W.Nonempty → X'.Nonempty → T.Nonempty →
    W ⊆ bohrSet (Finset.univ.image γ) ρ →
    X' ⊆ bohrSet (Finset.univ.image γ) ρ →
    T ⊆ bohrSet (Finset.univ.image γ) ρ →
    0 < εs →
    (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty →
    εs ≤ |scaledDisc455 (bohrSet (Finset.univ.image γ) ρ) W X' T - 1| →
    ‖inSum448 γ W X' T‖ ≤ εs / 2 →
    ∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧ 0 < τE ∧ τE ≤ 1 / 4 ∧
      τE ≤ ‖relCoeff264 W χ‖ ∧
      min (1 / 16)
        ((1 / 1024) * εs ^ 2 *
          (((X'.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) /
            ((W.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)))) ≤
        τE ^ 2

/-! ## §2. The counterexample group `ZMod 5 × ZMod 19` -/

/-- The exponent product group (order `95`). -/
abbrev G476 : Type := ZMod 5 × ZMod 19

/-- Primitive 5th root `exp(2πi/5)`. -/
noncomputable def zeta5_476 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

theorem zeta5_476_prim : IsPrimitiveRoot zeta5_476 5 :=
  Complex.isPrimitiveRoot_exp 5 (by norm_num)

/-- Primitive 19th root `exp(2πi/19)`. -/
noncomputable def zeta19_476 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 19)

theorem zeta19_476_prim : IsPrimitiveRoot zeta19_476 19 :=
  Complex.isPrimitiveRoot_exp 19 (by norm_num)

/-- The standard character of `ZMod 5` at `zeta5`. -/
noncomputable def psi5_476 : AddChar (ZMod 5) ℂ :=
  AddChar.zmodChar 5 zeta5_476_prim.pow_eq_one

theorem psi5_476_apply (a : ZMod 5) :
    psi5_476 a = zeta5_476 ^ a.val :=
  AddChar.zmodChar_apply _ a

/-- The standard character of `ZMod 19` at `zeta19`. -/
noncomputable def psi19_476 : AddChar (ZMod 19) ℂ :=
  AddChar.zmodChar 19 zeta19_476_prim.pow_eq_one

theorem psi19_476_apply (a : ZMod 19) :
    psi19_476 a = zeta19_476 ^ a.val :=
  AddChar.zmodChar_apply _ a

theorem psi5_476_eq_one_iff {p : ZMod 5} : psi5_476 p = 1 ↔ p = 0 := by
  rw [psi5_476_apply, zeta5_476_prim.pow_eq_one_iff_dvd]
  constructor
  · intro h
    have hv : p.val < 5 := ZMod.val_lt p
    have hv0 : p.val = 0 := by omega
    exact ZMod.val_injective 5 (by rw [hv0]; simp)
  · intro hp
    rw [hp]; simp

/-- Pullback of a `ZMod 5` character along the first projection. -/
noncomputable def fstChar476 (χ : AddChar (ZMod 5) ℂ) :
    AddChar G476 ℂ :=
  χ.compAddMonoidHom (AddMonoidHom.fst (ZMod 5) (ZMod 19))

theorem fstChar476_apply (χ : AddChar (ZMod 5) ℂ) (p : ZMod 5) (q : ZMod 19) :
    fstChar476 χ (p, q) = χ p := rfl

/-- Pullback of a `ZMod 19` character along the second projection. -/
noncomputable def sndChar476 (χ : AddChar (ZMod 19) ℂ) :
    AddChar G476 ℂ :=
  χ.compAddMonoidHom (AddMonoidHom.snd (ZMod 5) (ZMod 19))

theorem sndChar476_apply (χ : AddChar (ZMod 19) ℂ) (p : ZMod 5) (q : ZMod 19) :
    sndChar476 χ (p, q) = χ q := rfl

/-- The spectral family `Γ`: one character, the `ZMod 5` generator
pulled back to the first factor. -/
noncomputable def gamma476 : Fin 1 → AddChar G476 ℂ :=
  fun _ => fstChar476 psi5_476

theorem gamma476_apply (i : Fin 1) (p : ZMod 5) (q : ZMod 19) :
    gamma476 i (p, q) = psi5_476 p := rfl

theorem image_gamma476 :
    Finset.univ.image gamma476 = {fstChar476 psi5_476} := by
  ext ψ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    rfl
  · rintro rfl
    exact ⟨0, rfl⟩

theorem card_image_gamma476 :
    ((Finset.univ.image gamma476).card : ℝ) = 1 := by
  rw [image_gamma476]; simp

/-- The Paley set `Q ⊆ ZMod 19`: nonzero quadratic residues. -/
def QR19_476 : Finset (ZMod 19) := {1, 4, 5, 6, 7, 9, 11, 16, 17}

theorem card_QR19_476 : QR19_476.card = 9 := by decide

theorem QR19_476_nonempty : QR19_476.Nonempty := ⟨1, by decide⟩

/-- **Difference-set counts:** `#{(r,s)∈Q² : s-r=d}` is `9` for
`d=0` and `4` otherwise (finite check over `ZMod 19`). -/
theorem diffCount19_476 (d : ZMod 19) :
    ((QR19_476 ×ˢ QR19_476).filter (fun p => p.2 - p.1 = d)).card =
      if d = 0 then 9 else 4 := by
  revert d
  decide

/-- The Bohr set at the counterexample radius: the fibre `{0}×ZMod 19`. -/
def B476 : Finset G476 := {0} ×ˢ Finset.univ

/-- `W = {0} × Q`. -/
def W476 : Finset G476 := {0} ×ˢ QR19_476

/-- `X' = {0} × Q` (equal to `W` here). -/
def X476 : Finset G476 := {0} ×ˢ QR19_476

/-- `T = {(0,0)}`. -/
def T476 : Finset G476 := {0} ×ˢ {0}

theorem card_B476 : B476.card = 19 := by
  simp [B476]

theorem card_W476 : W476.card = 9 := by
  simp [W476, card_QR19_476]

theorem card_X476 : X476.card = 9 := by
  simp [X476, card_QR19_476]

theorem card_T476 : T476.card = 1 := by
  simp [T476]

theorem W476_nonempty : W476.Nonempty := ⟨(0, 1), by simp [W476, QR19_476]⟩

theorem X476_nonempty : X476.Nonempty := ⟨(0, 1), by simp [X476, QR19_476]⟩

theorem T476_nonempty : T476.Nonempty := ⟨(0, 0), by simp [T476]⟩

theorem T476_eq : T476 = {(0, 0)} := by
  ext x
  obtain ⟨p, q⟩ := x
  simp [T476, Prod.ext_iff]

/-! ## §3. Chord bounds on `ZMod 5`: the Bohr set is the fibre -/

theorem norm_exp_sub_one_sq476 (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 2 - 2 * Real.cos θ := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.one_re, Complex.one_im]
  have h := Real.cos_sq_add_sin_sq θ
  linear_combination h

theorem norm_psi5_476_eq (p : ZMod 5) :
    ‖psi5_476 p - 1‖ =
      2 * Real.sin (Real.pi * ((min p.val (5 - p.val) : ℕ) : ℝ) / 5) := by
  set v := p.val with hvdef
  have hv : v < 5 := ZMod.val_lt p
  have hexp : psi5_476 p =
      Complex.exp (((2 * Real.pi * (v : ℝ) / 5 : ℝ) : ℂ) * Complex.I) := by
    rw [psi5_476_apply, zeta5_476]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsq1 : ‖psi5_476 p - 1‖ ^ 2 =
      2 - 2 * Real.cos (2 * Real.pi * (v : ℝ) / 5) := by
    rw [hexp]
    exact norm_exp_sub_one_sq476 _
  have hsq2 : (2 : ℝ) - 2 * Real.cos (2 * Real.pi * (v : ℝ) / 5) =
      (2 * Real.sin (Real.pi * ((min v (5 - v) : ℕ) : ℝ) / 5)) ^ 2 := by
    have harg : (2 * Real.pi * (v : ℝ) / 5) = 2 * (Real.pi * (v : ℝ) / 5) := by ring
    rw [harg, Real.cos_two_mul]
    by_cases hv2 : v ≤ 2
    · have hmin : min v (5 - v) = v := by omega
      rw [hmin]
      linear_combination -4 * Real.cos_sq_add_sin_sq (Real.pi * (v : ℝ) / 5)
    · have hv5 : v ≤ 5 := by omega
      have hmin : min v (5 - v) = 5 - v := by omega
      have hcast : (((5 - v : ℕ)) : ℝ) = 5 - (v : ℝ) := by
        rw [Nat.cast_sub hv5]; simp
      have hsin : Real.sin (Real.pi * (v : ℝ) / 5) =
          Real.sin (Real.pi * (((5 - v : ℕ)) : ℝ) / 5) := by
        have hpi : Real.pi * (v : ℝ) / 5 =
            Real.pi - Real.pi * (((5 - v : ℕ)) : ℝ) / 5 := by
          rw [hcast]; ring
        rw [hpi, Real.sin_pi_sub]
      rw [hmin, ← hsin]
      linear_combination -4 * Real.cos_sq_add_sin_sq (Real.pi * (v : ℝ) / 5)
  have hsin_nonneg :
      0 ≤ Real.sin (Real.pi * ((min v (5 - v) : ℕ) : ℝ) / 5) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · have h1 : ((min v (5 - v) : ℕ) : ℝ) ≤ 5 := by
        have h2 : min v (5 - v) ≤ 5 := by omega
        exact_mod_cast h2
      have hpi := Real.pi_pos
      have hmul : Real.pi * ((min v (5 - v) : ℕ) : ℝ) ≤ Real.pi * 5 :=
        mul_le_mul_of_nonneg_left h1 hpi.le
      linarith [hmul, hpi]
  have habs := (sq_eq_sq_iff_abs_eq_abs _ _).mp (hsq1.trans hsq2)
  rwa [abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (by linarith [hsin_nonneg])] at habs

theorem norm_psi5_476_gt {p : ZMod 5} (hp : p ≠ 0) :
    (101 : ℝ) / 200 < ‖psi5_476 p - 1‖ := by
  set d := min p.val (5 - p.val) with hddef
  have hvlt : p.val < 5 := ZMod.val_lt p
  have hv0 : p.val ≠ 0 := by
    intro h
    apply hp
    exact ZMod.val_injective 5 (by rw [h]; simp)
  have hd1 : 1 ≤ d := by omega
  have hd2 : d ≤ 2 := by omega
  rw [norm_psi5_476_eq]
  have hsin56 : (101 : ℝ) / 400 < Real.sin (Real.pi / 5) := by
    have hx1 : (3 : ℝ) / 5 < Real.pi / 5 := by linarith [Real.pi_gt_three]
    have hx2 : Real.pi / 5 ≤ 63 / 100 := by linarith [Real.pi_lt_d2]
    have hxpos : (0 : ℝ) < Real.pi / 5 := by linarith [Real.pi_pos]
    have h1 := Real.sin_gt_sub_cube hxpos
    have hcube2 : (Real.pi / 5) ^ 3 / 6 ≤ 1 / 20 := by
      have h63 : ((63 : ℝ) / 100) ^ 3 / 6 ≤ 1 / 20 := by norm_num
      have hcube : (Real.pi / 5) ^ 3 ≤ ((63 : ℝ) / 100) ^ 3 :=
        pow_le_pow_left₀ hxpos.le hx2 3
      linarith [hcube, h63]
    linarith [h1, hx1, hcube2]
  have hsinmono : Real.sin (Real.pi / 5) ≤
      Real.sin (Real.pi * (d : ℝ) / 5) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · linarith [Real.pi_pos]
    · have hd2R : (d : ℝ) ≤ 2 := by exact_mod_cast hd2
      have hpi := Real.pi_pos
      have hmul : Real.pi * (d : ℝ) ≤ Real.pi * 2 :=
        mul_le_mul_of_nonneg_left hd2R hpi.le
      linarith [hmul, hpi]
    · have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hpi := Real.pi_pos
      have hmul : Real.pi * (1 : ℝ) ≤ Real.pi * (d : ℝ) :=
        mul_le_mul_of_nonneg_left hd1R hpi.le
      linarith [hmul]
  have hgoal : (101 : ℝ) / 200 < 2 * Real.sin (Real.pi / 5) := by linarith [hsin56]
  have hgoal2 : 2 * Real.sin (Real.pi / 5) ≤
      2 * Real.sin (Real.pi * (d : ℝ) / 5) := by linarith [hsinmono]
  -- the goal's `min` is definitionally `d`
  show (101 : ℝ) / 200 <
    2 * Real.sin (Real.pi * ((min p.val (5 - p.val) : ℕ) : ℝ) / 5)
  have hdcast : ((min p.val (5 - p.val) : ℕ) : ℝ) = (d : ℝ) := rfl
  rw [hdcast]
  linarith [hgoal, hgoal2]

/-- **Bohr set at any radius `≤ 101/200`** (in particular `1/2` and its
regular dilates) is exactly the fibre `B476`. -/
theorem bohr476_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 101 / 200) :
    bohrSet (Finset.univ.image gamma476) r = B476 := by
  ext x
  obtain ⟨p, q⟩ := x
  rw [mem_bohrSet, image_gamma476]
  simp only [Finset.mem_singleton, forall_eq]
  constructor
  · intro h
    simp only [fstChar476_apply] at h
    have hp : p = 0 := by
      by_contra hp
      have hgt := norm_psi5_476_gt hp
      linarith [h, hgt, hr1]
    simp [B476, hp]
  · intro h
    have hp : p = 0 := by
      simp only [B476, Finset.mem_product, Finset.mem_singleton,
        Finset.mem_univ, and_true] at h
      exact h
    rw [fstChar476_apply, hp]
    simp [hr0]

theorem bohr476_half :
    bohrSet (Finset.univ.image gamma476) (1 / 2) = B476 :=
  bohr476_eq (by norm_num) (by norm_num)

theorem regular476 : IsRegularBohr (Finset.univ.image gamma476) (1 / 2) := by
  intro δ hδ0 hδle
  rw [card_image_gamma476] at hδle
  have hδ100 : δ ≤ 1 / 100 := by
    have h1 : (100 : ℝ) * 1 = 100 := by norm_num
    rw [h1] at hδle
    exact hδle
  have e1 : (1 - δ) * (1 / 2 : ℝ) ≤ 101 / 200 := by linarith [hδ100, hδ0]
  have e2 : (1 + δ) * (1 / 2 : ℝ) ≤ 101 / 200 := by linarith [hδ100]
  have e1' : (0 : ℝ) ≤ (1 - δ) * (1 / 2) := by linarith [hδ100]
  have e2' : (0 : ℝ) ≤ (1 + δ) * (1 / 2) := by linarith [hδ0]
  rw [card_image_gamma476, bohr476_eq e1' e1, bohr476_eq e2' e2,
    bohr476_half, card_B476]
  constructor <;> nlinarith [hδ0]

/-! ## §4. Coordinate kernel and span characters -/

theorem coordKer476_eq : coordKer gamma476 = B476 := by
  ext x
  obtain ⟨p, q⟩ := x
  rw [mem_coordKer]
  simp only [B476, Finset.mem_product, Finset.mem_singleton,
    Finset.mem_univ, and_true]
  constructor
  · intro h
    have h0 := h 0
    rw [gamma476_apply] at h0
    exact psi5_476_eq_one_iff.mp h0
  · intro hp i
    rw [gamma476_apply, hp]
    simp

theorem mem_coordKer476 {p : ZMod 5} {q : ZMod 19} :
    (p, q) ∈ coordKer gamma476 ↔ p = 0 := by
  rw [coordKer476_eq]
  simp [B476, eq_comm]

theorem fstChar476_injective : Function.Injective fstChar476 := by
  intro χ1 χ2 h
  ext a
  have h2 := DFunLike.congr_fun h (a, 0)
  simpa [fstChar476_apply] using h2

theorem fstChar476_mem_span (χ1 : AddChar (ZMod 5) ℂ) :
    fstChar476 χ1 ∈ spanChars268 gamma476 := by
  rw [mem_spanChars268]
  rintro ⟨p, q⟩ hy
  rw [mem_coordKer476] at hy
  simp [fstChar476_apply, hy]

theorem span476_eq_image :
    spanChars268 gamma476 = Finset.univ.image fstChar476 := by
  ext χ
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hχ
    rw [mem_spanChars268] at hχ
    refine ⟨χ.compAddMonoidHom (AddMonoidHom.inl (ZMod 5) (ZMod 19)), ?_⟩
    ext x
    obtain ⟨p, q⟩ := x
    have hdecomp : χ (p, q) = χ (p, 0) * χ (0, q) := by
      have hxy : (p, (0 : ZMod 19)) + ((0 : ZMod 5), q) = (p, q) := by
        simp [Prod.add_def]
      rw [← hxy, AddChar.map_add_eq_mul]
    have h0q : χ ((0 : ZMod 5), q) = 1 := by
      apply hχ
      rw [mem_coordKer476]
    simp only [fstChar476_apply]
    show χ.compAddMonoidHom (AddMonoidHom.inl (ZMod 5) (ZMod 19)) p = χ (p, q)
    rw [hdecomp, h0q, mul_one]
    rfl
  · rintro ⟨χ1, rfl⟩
    exact fstChar476_mem_span χ1

theorem card_span476 : (spanChars268 gamma476).card = 5 := by
  rw [span476_eq_image, Finset.card_image_of_injective _ fstChar476_injective,
    Finset.card_univ, AddChar.card_eq, ZMod.card 5]

/-- Out-of-span witness: pullback of the `ZMod 19` generator. -/
theorem sndChar476_notMem_span :
    sndChar476 psi19_476 ∉ spanChars268 gamma476 := by
  intro hmem
  rw [mem_spanChars268] at hmem
  have h1 := hmem (0, 1) (by rw [mem_coordKer476])
  rw [sndChar476_apply, psi19_476_apply] at h1
  rw [ZMod.val_one'' (show (19 : ℕ) ≠ 1 by norm_num)] at h1
  have hdvd : (19 : ℕ) ∣ 1 :=
    (zeta19_476_prim.pow_eq_one_iff_dvd 1).mp h1
  norm_num at hdvd

theorem outspan476_nonempty :
    (Finset.univ.filter
      (fun χ : AddChar G476 ℂ => χ ∉ spanChars268 gamma476)).Nonempty :=
  ⟨sndChar476 psi19_476,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, sndChar476_notMem_span⟩⟩

/-! ## §5. Relative coefficients on the counterexample data -/

theorem rel_W476_of_span {χ : AddChar G476 ℂ} (hχ : χ ∈ spanChars268 gamma476) :
    relCoeff264 W476 χ = 1 := by
  rw [span476_eq_image] at hχ
  obtain ⟨χ1, -, rfl⟩ := Finset.mem_image.mp hχ
  rw [relCoeff264_apply442 W476_nonempty, card_W476]
  simp only [W476, Finset.sum_product, Finset.sum_singleton,
    fstChar476_apply]
  simp [card_QR19_476]

theorem rel_T476_of_span {χ : AddChar G476 ℂ} (hχ : χ ∈ spanChars268 gamma476) :
    relCoeff264 T476 χ = 1 := by
  rw [span476_eq_image] at hχ
  obtain ⟨χ1, -, rfl⟩ := Finset.mem_image.mp hχ
  rw [relCoeff264_apply442 T476_nonempty, card_T476, T476_eq]
  simp [fstChar476_apply]

theorem rel_X476_of_span {χ : AddChar G476 ℂ} (hχ : χ ∈ spanChars268 gamma476) :
    relCoeff264 X476 χ = 1 := by
  rw [span476_eq_image] at hχ
  obtain ⟨χ1, -, rfl⟩ := Finset.mem_image.mp hχ
  rw [relCoeff264_apply442 X476_nonempty, card_X476]
  simp only [X476, Finset.sum_product, Finset.sum_singleton,
    fstChar476_apply]
  simp [card_QR19_476]

theorem term476_eq_one_of_span {χ : AddChar G476 ℂ}
    (hχ : χ ∈ spanChars268 gamma476) :
    term448 W476 X476 T476 χ = 1 := by
  unfold term448
  rw [rel_W476_of_span hχ, rel_X476_of_span hχ, rel_T476_of_span hχ]
  simp

/-- **`inSum476 = 4`:** every span term is `1` and `|span ∖ {0}| = 4`. -/
theorem inSum476_eq : inSum448 gamma476 W476 X476 T476 = 4 := by
  unfold inSum448
  have h0mem : (0 : AddChar G476 ℂ) ∈ spanChars268 gamma476 := by
    rw [mem_spanChars268]
    intro y _
    simp
  have hcard : ((spanChars268 gamma476).erase 0).card = 4 := by
    rw [Finset.card_erase_of_mem h0mem, card_span476]
  rw [Finset.sum_congr rfl (fun χ hχ => term476_eq_one_of_span
    (Finset.mem_of_mem_erase hχ))]
  rw [Finset.sum_const, hcard]
  simp

/-- **Scaled discrepancy = `95/9`** (pair count `9`, all pairs land in `W`). -/
theorem scaledDisc476 :
    scaledDisc455 B476 W476 X476 T476 = 95 / 9 := by
  have hsum : (∑ x ∈ T476, ∑ y ∈ X476,
        if x + y ∈ W476 then ((W476.card : ℝ) / (B476.card : ℝ))⁻¹ else 0) =
      9 * ((9 : ℝ) / 19)⁻¹ := by
    rw [T476_eq, Finset.sum_singleton]
    have hterm : ∀ y ∈ X476,
        (if ((0, 0) : G476) + y ∈ W476 then ((W476.card : ℝ) / (B476.card : ℝ))⁻¹
          else 0) = ((9 : ℝ) / 19)⁻¹ := by
      intro y hy
      obtain ⟨a, b⟩ := y
      have hyW : (a, b) ∈ W476 := hy
      have hxy : ((0, 0) : G476) + (a, b) = (a, b) := by
        simp [Prod.add_def]
      rw [hxy]
      simp only [hyW, ↓reduceIte, card_W476, card_B476]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_X476]
    simp
  unfold scaledDisc455 discNorm442
  rw [hsum, card_T476, card_X476]
  have hG : ((Fintype.card G476 : ℝ)) = 95 := by
    simp [G476, Fintype.card_prod, ZMod.card]
  rw [hG, card_B476]
  norm_num

theorem dev476 : (9 : ℝ) ≤ |scaledDisc455 B476 W476 X476 T476 - 1| := by
  rw [scaledDisc476]
  norm_num

/-! ## §6. Paley difference set: `‖rel_Q η‖² = 5/81` for `η ≠ 0` -/

theorem relQR19_476_norm_sq {η : AddChar (ZMod 19) ℂ} (hη : η ≠ 0) :
    ‖relCoeff264 QR19_476 η‖ ^ 2 = 5 / 81 := by
  classical
  set S : ℂ := ∑ r ∈ QR19_476, (starRingEnd ℂ) (η r) with hSdef
  have hrel : relCoeff264 QR19_476 η = ((9 : ℂ))⁻¹ * S := by
    rw [relCoeff264_apply442 QR19_476_nonempty, card_QR19_476]
    rfl
  have hconjS : (starRingEnd ℂ) S = ∑ s ∈ QR19_476, η s := by
    rw [hSdef, map_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp
  have hterm : ∀ r ∈ QR19_476, ∀ s ∈ QR19_476,
      (starRingEnd ℂ) (η r) * η s = η (s - r) := by
    intro r _ s _
    rw [AddChar.map_sub_eq_div, div_eq_inv_mul, AddChar.inv_apply_eq_conj]
  have hprod1 : S * (starRingEnd ℂ) S =
      ∑ p ∈ QR19_476 ×ˢ QR19_476, η (p.2 - p.1) := by
    rw [hSdef, hconjS, Finset.sum_mul_sum]
    rw [← Finset.sum_product']
    apply Finset.sum_congr rfl
    rintro ⟨r, s⟩ hps
    simp only [Finset.mem_product] at hps
    exact hterm r hps.1 s hps.2
  have hprod2 : (∑ p ∈ QR19_476 ×ˢ QR19_476, η (p.2 - p.1)) = 5 := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := QR19_476 ×ˢ QR19_476) (t := (Finset.univ : Finset (ZMod 19)))
      (g := fun p => p.2 - p.1)
      (fun p _ => Finset.mem_univ _)]
    have hinner : ∀ d : ZMod 19,
        (∑ p ∈ (QR19_476 ×ˢ QR19_476).filter (fun p => p.2 - p.1 = d),
          η (p.2 - p.1)) =
          ((if d = 0 then (9 : ℂ) else 4) * η d) := by
      intro d
      have hconst : ∀ p ∈ (QR19_476 ×ˢ QR19_476).filter
          (fun p => p.2 - p.1 = d), η (p.2 - p.1) = η d := by
        intro p hp
        simp only [Finset.mem_filter] at hp
        rw [hp.2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, diffCount19_476 d]
      by_cases hd : d = 0 <;> simp [hd, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun d _ => hinner d)]
    have hsumη : (∑ d : ZMod 19, η d) = 0 :=
      AddChar.sum_eq_zero_iff_ne_zero.mpr hη
    have herase : (∑ d ∈ (Finset.univ : Finset (ZMod 19)).erase 0, η d) = -1 := by
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod 19)) η
        (Finset.mem_univ 0)
      rw [hsumη] at hsplit
      simp only [AddChar.map_zero_eq_one] at hsplit
      linear_combination hsplit
    rw [← Finset.add_sum_erase (Finset.univ : Finset (ZMod 19))
      (fun d => (if d = 0 then (9 : ℂ) else 4) * η d) (Finset.mem_univ 0)]
    have h0 : ((if (0 : ZMod 19) = 0 then (9 : ℂ) else 4) * η 0) = 9 := by
      simp
    have herase2 : (∑ d ∈ (Finset.univ : Finset (ZMod 19)).erase 0,
        (if d = 0 then (9 : ℂ) else 4) * η d) =
        4 * ∑ d ∈ (Finset.univ : Finset (ZMod 19)).erase 0, η d := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.mem_erase] at hd
      simp [hd.1]
    rw [h0, herase2, herase]
    norm_num
  have hprod : S * (starRingEnd ℂ) S = 5 := hprod1.trans hprod2
  have hnormSq : Complex.normSq S = 5 := by
    have h : ((Complex.normSq S : ℝ) : ℂ) = 5 := by
      rw [← Complex.mul_conj]
      exact hprod
    exact_mod_cast h
  have hS2 : ‖S‖ ^ 2 = 5 := by
    rw [Complex.sq_norm, hnormSq]
  rw [hrel, norm_mul]
  have h9 : ‖((9 : ℂ))⁻¹‖ = 1 / 9 := by norm_num
  rw [h9, mul_pow, hS2]
  norm_num

/-! ## §7. Active characters: `‖rel_W χ‖² = 5/81` -/

theorem norm_rel_W476_sq_of_active {χ : AddChar G476 ℂ}
    (hact : ∃ y ∈ coordKer gamma476, χ y ≠ 1) :
    ‖relCoeff264 W476 χ‖ ^ 2 = 5 / 81 := by
  obtain ⟨⟨p, q⟩, hy, hχne⟩ := hact
  rw [mem_coordKer476] at hy
  subst hy
  -- the second-factor character `η (r) = χ (0, r)`
  set η : AddChar (ZMod 19) ℂ :=
    χ.compAddMonoidHom (AddMonoidHom.inr (ZMod 5) (ZMod 19)) with hηdef
  have hηapply : ∀ r : ZMod 19, η r = χ (0, r) := fun r => rfl
  have hη : η ≠ 0 := by
    intro hη0
    apply hχne
    rw [← hηapply q, hη0]
    simp
  have hrelW : relCoeff264 W476 χ = relCoeff264 QR19_476 η := by
    rw [relCoeff264_apply442 W476_nonempty, relCoeff264_apply442 QR19_476_nonempty,
      card_W476, card_QR19_476]
    congr 1
  rw [hrelW]
  exact relQR19_476_norm_sq hη

/-! ## §8. Main theorem -/

/-- **`AlphaIndependent476` is false.**  At the §2–§7 data every
hypothesis holds (`ρ=1/2≤2`, regular, subsets of the Bohr fibre,
`εs=9≤|D̃-1|=86/9`, `‖inSum‖=4≤9/2`, out-of-span characters exist),
but every active `χ` has `‖rel_Wχ‖²=5/81<1/16=min(1/16,(1/1024)·9²·1)`,
contradicting `min(1/16,…)≤τE²` with `τE≤‖rel_Wχ‖`. -/
theorem not_alphaIndependent476 : ¬ AlphaIndependent476 (G := G476) := by
  intro hAlpha
  have hWsub : W476 ⊆ bohrSet (Finset.univ.image gamma476) (1 / 2) := by
    rw [bohr476_half]
    intro x hx
    obtain ⟨p, q⟩ := x
    simp only [W476, Finset.mem_product, Finset.mem_singleton] at hx
    simp [B476, hx.1]
  have hXsub : X476 ⊆ bohrSet (Finset.univ.image gamma476) (1 / 2) := by
    rw [bohr476_half]
    intro x hx
    obtain ⟨p, q⟩ := x
    simp only [X476, Finset.mem_product, Finset.mem_singleton] at hx
    simp [B476, hx.1]
  have hTsub : T476 ⊆ bohrSet (Finset.univ.image gamma476) (1 / 2) := by
    rw [bohr476_half]
    intro x hx
    obtain ⟨p, q⟩ := x
    simp only [T476, Finset.mem_product, Finset.mem_singleton] at hx
    simp [B476, hx.1]
  have hdev : (9 : ℝ) ≤
      |scaledDisc455 (bohrSet (Finset.univ.image gamma476) (1 / 2))
        W476 X476 T476 - 1| := by
    rw [bohr476_half]
    exact dev476
  have hin : ‖inSum448 gamma476 W476 X476 T476‖ ≤ (9 : ℝ) / 2 := by
    rw [inSum476_eq]
    norm_num
  obtain ⟨χ, τE, hact, hτpos, _hτ14, hτle, hbound⟩ :=
    hAlpha gamma476 (ρ := 1 / 2) (εs := 9) (by norm_num) (by norm_num)
      regular476 (by rw [card_image_gamma476]; norm_num)
      W476_nonempty X476_nonempty T476_nonempty hWsub hXsub hTsub
      (by norm_num) outspan476_nonempty hdev hin
  have hrel2 : ‖relCoeff264 W476 χ‖ ^ 2 = 5 / 81 :=
    norm_rel_W476_sq_of_active hact
  have hτle2 : τE ^ 2 ≤ 5 / 81 := by
    have h := pow_le_pow_left₀ hτpos.le hτle 2
    rwa [hrel2] at h
  rw [bohr476_half, card_B476, card_W476, card_X476] at hbound
  have hbound16 : (1 / 16 : ℝ) ≤ τE ^ 2 := by
    have hterm : (1 / 16 : ℝ) ≤ (1 / 1024) * (9 : ℝ) ^ 2 *
        ((((9 : ℕ) : ℝ) / ((19 : ℕ) : ℝ)) /
          (((9 : ℕ) : ℝ) / ((19 : ℕ) : ℝ))) := by norm_num
    rw [min_eq_left hterm] at hbound
    exact hbound
  linarith [hbound16, hτle2]

end

#print axioms inSum476_eq
#print axioms scaledDisc476
#print axioms relQR19_476_norm_sq
#print axioms norm_rel_W476_sq_of_active
#print axioms not_alphaIndependent476

end Erdos787Analytic.Sub480Sharp
