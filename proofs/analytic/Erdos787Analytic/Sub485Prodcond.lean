import Erdos787Analytic.Sub475TauE

/-!
# Sub482 — the `α`-independent Row gain under FULL prompt trim conditions

Scratch only: `C:\Temp\opencode\sub482_prodcond.lean`.
Namespace `Erdos787Analytic.Sub485Prodcond`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub482_prodcond.lean` (retry once).
No edits under `proofs/`.  All proofs complete.

## Normalisations (checked in tree)

* `discNorm442 B W X' T = (Σ_{x∈T,y∈X'} [x+y∈W]·(|W|/|B|)⁻¹)/(|T||X'|)`
  (`Sub446Cor.lean:334-337`).
* `scaledDisc455 B W X' T = (|G|/|B|)·discNorm442 B W X' T`
  (`Sub456OutSpan.lean:152-153`), and
  `((scaledDisc455-1:ℝ):ℂ) = inSum448 + outSum448`
  (`Sub456OutSpan.lean:159-163`); the prompt deviation below is the
  upper-side form `1+εs ≤ scaledDisc455`.
* `inSum448 γ W X' T = Σ_{χ∈spanChars268 γ ∖ {0}} term448 W X' T χ`,
  `term448 = conj(rel_Tχ·rel_{X'}χ)·rel_Wχ`
  (`Sub449OutSpan.lean:104-117`).
* `relCoeff264 A χ = (|A|:ℂ)⁻¹ Σ_{x∈A} conj(χx)` for nonempty `A`
  (`Sub446Cor.relCoeff264_apply442`), i.e. on `ZMod N`,
  `rel_A(k) = (1/|A|) Σ_{x∈A} ζ_N^{-kx}`.
* Sub463 (`tauE460`) proves the gain **with** the factor
  `α_{X'}·δB·α_B²/4`; Sub475 disproved the unscaled `TauE460` form
  (no inSum hypothesis, `ZMod 4`); Sub480 disproved the scaled
  `α`-independent form plus `‖inSum448‖ ≤ εs/2` for arbitrary
  `W,X',T ⊆ B` (`T={(0,0)}` violating carrier and row conditions).
  The question here is the scaled `α`-independent form under the
  **full prompt produced trim conditions** (§1 `ProdCond482`):
  `T ⊆ W` with `|T| ≥ (η/k)|W|` (`η=1/(10000d)`, `d=9216k²`),
  pointwise row `g(x) < 1-1/d` on `T`, upper scaled deviation
  `1+εs ≤ D̃`, and the prompt-simplified in-span bound
  `‖inSum448‖ ≤ (εs/2)·(|G|/√(|T||X'|))` (Sub471 `InSumBound471`
  shape, dropping the factor `√(αδB) ≤ 1`).

## Answer

`ProdCond482` (§1) is **false**: `not_prodCond482`.
Counterexample on `G = ZMod 11 × ZMod 23` (order 253):
`Γ = {χ}` the pullback of the standard character of `ZMod 11` to the
first factor, `ρ = 1/2`, `B = Bohr(Γ,ρ) = {0}×ZMod 23` (regular),
`W = X' = T = {0}×Q` where
`Q = {1,2,3,4,6,8,9,12,13,16,18} ⊆ ZMod 23` is the Paley
(quadratic-residue) `(23,11,5)` difference set, `εs = 9`, `k = 1`
(so `d = 9216`, `η/k = 1/92160000`).

Exact values (all proved below): `|B|=23`, `|W|=|X'|=|T|=11`
(so `|T|/|W| = 1 ≥ 1/20 ≥ 1/100 ≫ η/k`), `α_B=1/11`,
`α_W=α_{X'}=11/23`, `δB=11/23`; for every `x∈T`, row
`g(x)=115/121 < 1-1/9216`; `discNorm442 = 115/121`,
`scaledDisc455 = 1265/121`, so `1+9 ≤ D̃` (max `εs = 104/11`);
`inSum448 = 10 ≤ (9/2)·(253/11) = 207/2` (every span term is `1`,
span has 11 characters); for every active `χ`,
`‖rel_W χ‖² = 6/121 < 1/16 = min(1/16, (1/1024)·9²·1)`.
The last equality is `|Σ_{q∈Q} conj(ηq)|² = 6` for every nontrivial
`η` on `ZMod 23`, from the difference-set counts
`#{(r,s)∈Q² : s-r=d} = 11 (d=0), 5 (d≠0)` (`by decide`) and
`Σ_d η(d) = 0`.  Hence no active `χ` satisfies the claimed bound,
although **all** prompt produced conditions hold and `B` is regular.
So under the prompt-simplified in-span bound, trim conditions
(carrier `T⊆W`, size, pointwise rows) do **not** rescue an
`α`-independent (no `α_B²δB`) Row gain.

**Caveat (load-bearing, proved in §8):** this datum does *not*
satisfy the sharp tree in-span bound `‖inSum448‖ ≤ εs/2`
(equivalently `OutSpanDev452`'s `η ≤ (εu/2)√(α_{X'}δB)` form,
since `√(α_{X'}δB)·(|G|/√(|T||X'|)) = |G|/|B|` here):
`10 ≤ 9/2` is false.  The prompt simplification drops the factor
`|G|/√(|T||X'|)` (here `253/11`) from the sharp RHS, weakening it
by exactly that factor.  Broad search (`.md` report) found no
counterexample under the sharp bound; the sharp bound is the
load-bearing condition.  Out-of-span Cauchy–Schwarz ratio in this
instance: `Σ_out|rel_T||rel_{X'}| / (|G|/√(|T||X'|)) = 12/23`.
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

namespace Erdos787Analytic.Sub485Prodcond

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. The claim under full prompt produced trim conditions -/

/-- **α-independent Row gain under full prompt trim conditions (tested):**
for every regular Bohr datum (`Γ` nonempty image, `0<ρ≤2`) and
nonempty `W,X' ⊆ B`, `T ⊆ W` with carrier size
`|T| ≥ (η/k)|W|` (`η = 1/(10000d)`, `d = 9216k²`), pointwise row
`g(x) = E_{y∈X'}[1_W(x+y)]/γ_W < 1-1/d` for all `x∈T`
(`γ_W = |W|/|B|`; here `g` is written with the `discNorm442`
summand `((|W|/|B|)⁻¹)` divided by `|X'|`), upper scaled deviation
`1+εs ≤ scaledDisc455 B W X' T` (equivalently `E_T[g] ≥ α_B(1+εs)`),
and prompt-simplified in-span bound
`‖inSum448 γ W X' T‖ ≤ (εs/2)·(|G|/√(|T||X'|))`, there is an active
`χ` (nontrivial on `coordKer γ`, i.e. `χ ∉ spanChars268 γ`) with
`min (1/16) ((1/1024)·εs²·(α_{X'}/α_W)) ≤ ‖rel_W χ‖²`, where
`α_{X'} = |X'|/|B|`, `α_W = |W|/|B|`, `c = 1/1024`.
No `α_B` or `δB` factor appears. -/
def ProdCond482 : Prop :=
  ∀ {r : ℕ} (γ : Fin r → AddChar G ℂ) {ρ εs : ℝ} {k : ℕ},
    1 ≤ k → 0 < ρ → ρ ≤ 2 →
    IsRegularBohr (Finset.univ.image γ) ρ →
    0 < ((Finset.univ.image γ).card : ℝ) →
    ∀ {W X' T : Finset G}, W.Nonempty → X'.Nonempty → T.Nonempty →
    W ⊆ bohrSet (Finset.univ.image γ) ρ →
    X' ⊆ bohrSet (Finset.univ.image γ) ρ →
    T ⊆ W →
    ((1 / (10000 * (9216 * (k : ℝ) ^ 2))) / (k : ℝ)) * (W.card : ℝ) ≤
      (T.card : ℝ) →
    (∀ x ∈ T,
      (∑ y ∈ X', if x + y ∈ W then
        (((W.card : ℝ) /
          ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))⁻¹) else 0) /
        ((X'.card : ℝ)) < 1 - 1 / (9216 * (k : ℝ) ^ 2)) →
    0 < εs →
    (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty →
    1 + εs ≤ scaledDisc455 (bohrSet (Finset.univ.image γ) ρ) W X' T →
    ‖inSum448 γ W X' T‖ ≤ (εs / 2) *
      (((Fintype.card G : ℝ)) /
        Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) →
    ∃ χ : AddChar G ℂ,
      (∃ y ∈ coordKer γ, χ y ≠ 1) ∧
      min (1 / 16)
        ((1 / 1024) * εs ^ 2 *
          (((X'.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) /
            ((W.card : ℝ) / ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)))) ≤
        ‖relCoeff264 W χ‖ ^ 2

/-! ## §2. The counterexample group `ZMod 11 × ZMod 23` -/

/-- The exponent product group (order `253`). -/
abbrev G482 : Type := ZMod 11 × ZMod 23

/-- Primitive 11th root `exp(2πi/11)`. -/
noncomputable def zeta11_482 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 11)

theorem zeta11_482_prim : IsPrimitiveRoot zeta11_482 11 :=
  Complex.isPrimitiveRoot_exp 11 (by norm_num)

/-- Primitive 23th root `exp(2πi/23)`. -/
noncomputable def zeta23_482 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 23)

theorem zeta23_482_prim : IsPrimitiveRoot zeta23_482 23 :=
  Complex.isPrimitiveRoot_exp 23 (by norm_num)

/-- The standard character of `ZMod 11` at `zeta11`. -/
noncomputable def psi11_482 : AddChar (ZMod 11) ℂ :=
  AddChar.zmodChar 11 zeta11_482_prim.pow_eq_one

theorem psi11_482_apply (a : ZMod 11) :
    psi11_482 a = zeta11_482 ^ a.val :=
  AddChar.zmodChar_apply _ a

/-- The standard character of `ZMod 23` at `zeta23`. -/
noncomputable def psi23_482 : AddChar (ZMod 23) ℂ :=
  AddChar.zmodChar 23 zeta23_482_prim.pow_eq_one

theorem psi23_482_apply (a : ZMod 23) :
    psi23_482 a = zeta23_482 ^ a.val :=
  AddChar.zmodChar_apply _ a

theorem psi11_482_eq_one_iff {p : ZMod 11} : psi11_482 p = 1 ↔ p = 0 := by
  rw [psi11_482_apply, zeta11_482_prim.pow_eq_one_iff_dvd]
  constructor
  · intro h
    have hv : p.val < 11 := ZMod.val_lt p
    have hv0 : p.val = 0 := by omega
    exact ZMod.val_injective 11 (by rw [hv0]; simp)
  · intro hp
    rw [hp]; simp

/-- Pullback of a `ZMod 11` character along the first projection. -/
noncomputable def fstChar482 (χ : AddChar (ZMod 11) ℂ) :
    AddChar G482 ℂ :=
  χ.compAddMonoidHom (AddMonoidHom.fst (ZMod 11) (ZMod 23))

theorem fstChar482_apply (χ : AddChar (ZMod 11) ℂ) (p : ZMod 11) (q : ZMod 23) :
    fstChar482 χ (p, q) = χ p := rfl

/-- Pullback of a `ZMod 23` character along the second projection. -/
noncomputable def sndChar482 (χ : AddChar (ZMod 23) ℂ) :
    AddChar G482 ℂ :=
  χ.compAddMonoidHom (AddMonoidHom.snd (ZMod 11) (ZMod 23))

theorem sndChar482_apply (χ : AddChar (ZMod 23) ℂ) (p : ZMod 11) (q : ZMod 23) :
    sndChar482 χ (p, q) = χ q := rfl

/-- The spectral family `Γ`: one character, the `ZMod 11` generator
pulled back to the first factor. -/
noncomputable def gamma482 : Fin 1 → AddChar G482 ℂ :=
  fun _ => fstChar482 psi11_482

theorem gamma482_apply (i : Fin 1) (p : ZMod 11) (q : ZMod 23) :
    gamma482 i (p, q) = psi11_482 p := rfl

theorem image_gamma482 :
    Finset.univ.image gamma482 = {fstChar482 psi11_482} := by
  ext ψ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    rfl
  · rintro rfl
    exact ⟨0, rfl⟩

theorem card_image_gamma482 :
    ((Finset.univ.image gamma482).card : ℝ) = 1 := by
  rw [image_gamma482]; simp

/-- The Paley set `Q ⊆ ZMod 23`: nonzero quadratic residues. -/
def QR23_482 : Finset (ZMod 23) := {1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18}

theorem card_QR23_482 : QR23_482.card = 11 := by decide

theorem QR23_482_nonempty : QR23_482.Nonempty := ⟨1, by decide⟩

/-- **Difference-set counts:** `#{(r,s)∈Q² : s-r=d}` is `11` for
`d=0` and `5` otherwise (finite check over `ZMod 23`). -/
theorem diffCount23_482 (d : ZMod 23) :
    ((QR23_482 ×ˢ QR23_482).filter (fun p => p.2 - p.1 = d)).card =
      if d = 0 then 11 else 5 := by
  revert d
  decide

/-- The Bohr set at the counterexample radius: the fibre `{0}×ZMod 23`. -/
def B482 : Finset G482 := {0} ×ˢ Finset.univ

/-- `W = {0} × Q`. -/
def W482 : Finset G482 := {0} ×ˢ QR23_482

/-- `X' = {0} × Q` (equal to `W` here). -/
def X482 : Finset G482 := {0} ×ˢ QR23_482

/-- `T = W` here (the full carrier; this is what repairs Sub480's
singleton `T={(0,0)}` row/carrier violations). -/
def T482 : Finset G482 := W482

theorem card_B482 : B482.card = 23 := by
  simp [B482]

theorem card_W482 : W482.card = 11 := by
  simp [W482, card_QR23_482]

theorem card_X482 : X482.card = 11 := by
  simp [X482, card_QR23_482]

theorem card_T482 : T482.card = 11 := by
  simp [T482, W482, card_QR23_482]

theorem W482_nonempty : W482.Nonempty := ⟨(0, 1), by simp [W482, QR23_482]⟩

theorem X482_nonempty : X482.Nonempty := ⟨(0, 1), by simp [X482, QR23_482]⟩

theorem T482_nonempty : T482.Nonempty := W482_nonempty

theorem T482_eq_W : T482 = W482 := rfl

/-! ## §3. Chord bounds on `ZMod 11`: the Bohr set is the fibre -/

theorem norm_exp_sub_one_sq482 (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 2 - 2 * Real.cos θ := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.one_re, Complex.one_im]
  have h := Real.cos_sq_add_sin_sq θ
  linear_combination h

theorem norm_psi11_482_eq (p : ZMod 11) :
    ‖psi11_482 p - 1‖ =
      2 * Real.sin (Real.pi * ((min p.val (11 - p.val) : ℕ) : ℝ) / 11) := by
  set v := p.val with hvdef
  have hv : v < 11 := ZMod.val_lt p
  have hexp : psi11_482 p =
      Complex.exp (((2 * Real.pi * (v : ℝ) / 11 : ℝ) : ℂ) * Complex.I) := by
    rw [psi11_482_apply, zeta11_482]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsq1 : ‖psi11_482 p - 1‖ ^ 2 =
      2 - 2 * Real.cos (2 * Real.pi * (v : ℝ) / 11) := by
    rw [hexp]
    exact norm_exp_sub_one_sq482 _
  have hsq2 : (2 : ℝ) - 2 * Real.cos (2 * Real.pi * (v : ℝ) / 11) =
      (2 * Real.sin (Real.pi * ((min v (11 - v) : ℕ) : ℝ) / 11)) ^ 2 := by
    have harg : (2 * Real.pi * (v : ℝ) / 11) = 2 * (Real.pi * (v : ℝ) / 11) := by ring
    rw [harg, Real.cos_two_mul]
    by_cases hv2 : v ≤ 5
    · have hmin : min v (11 - v) = v := by omega
      rw [hmin]
      linear_combination -4 * Real.cos_sq_add_sin_sq (Real.pi * (v : ℝ) / 11)
    · have hv11 : v ≤ 11 := by omega
      have hmin : min v (11 - v) = 11 - v := by omega
      have hcast : (((11 - v : ℕ)) : ℝ) = 11 - (v : ℝ) := by
        rw [Nat.cast_sub hv11]; simp
      have hsin : Real.sin (Real.pi * (v : ℝ) / 11) =
          Real.sin (Real.pi * (((11 - v : ℕ)) : ℝ) / 11) := by
        have hpi : Real.pi * (v : ℝ) / 11 =
            Real.pi - Real.pi * (((11 - v : ℕ)) : ℝ) / 11 := by
          rw [hcast]; ring
        rw [hpi, Real.sin_pi_sub]
      rw [hmin, ← hsin]
      linear_combination -4 * Real.cos_sq_add_sin_sq (Real.pi * (v : ℝ) / 11)
  have hsin_nonneg :
      0 ≤ Real.sin (Real.pi * ((min v (11 - v) : ℕ) : ℝ) / 11) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · have h1 : ((min v (11 - v) : ℕ) : ℝ) ≤ 5 := by
        have h2 : min v (11 - v) ≤ 5 := by omega
        exact_mod_cast h2
      have hpi := Real.pi_pos
      have hmul : Real.pi * ((min v (11 - v) : ℕ) : ℝ) ≤ Real.pi * 5 :=
        mul_le_mul_of_nonneg_left h1 hpi.le
      linarith [hmul, hpi]
  have habs := (sq_eq_sq_iff_abs_eq_abs _ _).mp (hsq1.trans hsq2)
  rwa [abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (by linarith [hsin_nonneg])] at habs

theorem norm_psi11_482_gt {p : ZMod 11} (hp : p ≠ 0) :
    (101 : ℝ) / 200 < ‖psi11_482 p - 1‖ := by
  set d := min p.val (11 - p.val) with hddef
  have hvlt : p.val < 11 := ZMod.val_lt p
  have hv0 : p.val ≠ 0 := by
    intro h
    apply hp
    exact ZMod.val_injective 11 (by rw [h]; simp)
  have hd1 : 1 ≤ d := by omega
  have hd2 : d ≤ 5 := by omega
  rw [norm_psi11_482_eq]
  have hsin56 : (101 : ℝ) / 400 < Real.sin (Real.pi / 11) := by
    have hx1 : (3 : ℝ) / 11 < Real.pi / 11 := by linarith [Real.pi_gt_three]
    have hx2 : Real.pi / 11 ≤ 29 / 100 := by linarith [Real.pi_lt_d2]
    have hxpos : (0 : ℝ) < Real.pi / 11 := by linarith [Real.pi_pos]
    have h1 := Real.sin_gt_sub_cube hxpos
    have hcube2 : (Real.pi / 11) ^ 3 / 6 ≤ 1 / 200 := by
      have h29 : ((29 : ℝ) / 100) ^ 3 / 6 ≤ 1 / 200 := by norm_num
      have hcube : (Real.pi / 11) ^ 3 ≤ ((29 : ℝ) / 100) ^ 3 :=
        pow_le_pow_left₀ hxpos.le hx2 3
      linarith [hcube, h29]
    linarith [h1, hx1, hcube2]
  have hsinmono : Real.sin (Real.pi / 11) ≤
      Real.sin (Real.pi * (d : ℝ) / 11) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · linarith [Real.pi_pos]
    · have hd2R : (d : ℝ) ≤ 5 := by exact_mod_cast hd2
      have hpi := Real.pi_pos
      have hmul : Real.pi * (d : ℝ) ≤ Real.pi * 5 :=
        mul_le_mul_of_nonneg_left hd2R hpi.le
      linarith [hmul, hpi]
    · have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hpi := Real.pi_pos
      have hmul : Real.pi * (1 : ℝ) ≤ Real.pi * (d : ℝ) :=
        mul_le_mul_of_nonneg_left hd1R hpi.le
      linarith [hmul]
  have hgoal : (101 : ℝ) / 200 < 2 * Real.sin (Real.pi / 11) := by linarith [hsin56]
  have hgoal2 : 2 * Real.sin (Real.pi / 11) ≤
      2 * Real.sin (Real.pi * (d : ℝ) / 11) := by linarith [hsinmono]
  -- the goal's `min` is definitionally `d`
  show (101 : ℝ) / 200 <
    2 * Real.sin (Real.pi * ((min p.val (11 - p.val) : ℕ) : ℝ) / 11)
  have hdcast : ((min p.val (11 - p.val) : ℕ) : ℝ) = (d : ℝ) := rfl
  rw [hdcast]
  linarith [hgoal, hgoal2]

/-- **Bohr set at any radius `≤ 101/200`** (in particular `1/2` and its
regular dilates) is exactly the fibre `B482`. -/
theorem bohr482_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 101 / 200) :
    bohrSet (Finset.univ.image gamma482) r = B482 := by
  ext x
  obtain ⟨p, q⟩ := x
  rw [mem_bohrSet, image_gamma482]
  simp only [Finset.mem_singleton, forall_eq]
  constructor
  · intro h
    simp only [fstChar482_apply] at h
    have hp : p = 0 := by
      by_contra hp
      have hgt := norm_psi11_482_gt hp
      linarith [h, hgt, hr1]
    simp [B482, hp]
  · intro h
    have hp : p = 0 := by
      simp only [B482, Finset.mem_product, Finset.mem_singleton,
        Finset.mem_univ, and_true] at h
      exact h
    rw [fstChar482_apply, hp]
    simp [hr0]

theorem bohr482_half :
    bohrSet (Finset.univ.image gamma482) (1 / 2) = B482 :=
  bohr482_eq (by norm_num) (by norm_num)

theorem regular482 : IsRegularBohr (Finset.univ.image gamma482) (1 / 2) := by
  intro δ hδ0 hδle
  rw [card_image_gamma482] at hδle
  have hδ100 : δ ≤ 1 / 100 := by
    have h1 : (100 : ℝ) * 1 = 100 := by norm_num
    rw [h1] at hδle
    exact hδle
  have e1 : (1 - δ) * (1 / 2 : ℝ) ≤ 101 / 200 := by linarith [hδ100, hδ0]
  have e2 : (1 + δ) * (1 / 2 : ℝ) ≤ 101 / 200 := by linarith [hδ100]
  have e1' : (0 : ℝ) ≤ (1 - δ) * (1 / 2) := by linarith [hδ100]
  have e2' : (0 : ℝ) ≤ (1 + δ) * (1 / 2) := by linarith [hδ0]
  rw [card_image_gamma482, bohr482_eq e1' e1, bohr482_eq e2' e2,
    bohr482_half, card_B482]
  constructor <;> nlinarith [hδ0]

/-! ## §4. Coordinate kernel and span characters -/

theorem coordKer482_eq : coordKer gamma482 = B482 := by
  ext x
  obtain ⟨p, q⟩ := x
  rw [mem_coordKer]
  simp only [B482, Finset.mem_product, Finset.mem_singleton,
    Finset.mem_univ, and_true]
  constructor
  · intro h
    have h0 := h 0
    rw [gamma482_apply] at h0
    exact psi11_482_eq_one_iff.mp h0
  · intro hp i
    rw [gamma482_apply, hp]
    simp

theorem mem_coordKer482 {p : ZMod 11} {q : ZMod 23} :
    (p, q) ∈ coordKer gamma482 ↔ p = 0 := by
  rw [coordKer482_eq]
  simp [B482, eq_comm]

theorem fstChar482_injective : Function.Injective fstChar482 := by
  intro χ1 χ2 h
  ext a
  have h2 := DFunLike.congr_fun h (a, 0)
  simpa [fstChar482_apply] using h2

theorem fstChar482_mem_span (χ1 : AddChar (ZMod 11) ℂ) :
    fstChar482 χ1 ∈ spanChars268 gamma482 := by
  rw [mem_spanChars268]
  rintro ⟨p, q⟩ hy
  rw [mem_coordKer482] at hy
  simp [fstChar482_apply, hy]

theorem span482_eq_image :
    spanChars268 gamma482 = Finset.univ.image fstChar482 := by
  ext χ
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hχ
    rw [mem_spanChars268] at hχ
    refine ⟨χ.compAddMonoidHom (AddMonoidHom.inl (ZMod 11) (ZMod 23)), ?_⟩
    ext x
    obtain ⟨p, q⟩ := x
    have hdecomp : χ (p, q) = χ (p, 0) * χ (0, q) := by
      have hxy : (p, (0 : ZMod 23)) + ((0 : ZMod 11), q) = (p, q) := by
        simp [Prod.add_def]
      rw [← hxy, AddChar.map_add_eq_mul]
    have h0q : χ ((0 : ZMod 11), q) = 1 := by
      apply hχ
      rw [mem_coordKer482]
    simp only [fstChar482_apply]
    show χ.compAddMonoidHom (AddMonoidHom.inl (ZMod 11) (ZMod 23)) p = χ (p, q)
    rw [hdecomp, h0q, mul_one]
    rfl
  · rintro ⟨χ1, rfl⟩
    exact fstChar482_mem_span χ1

theorem card_span482 : (spanChars268 gamma482).card = 11 := by
  rw [span482_eq_image, Finset.card_image_of_injective _ fstChar482_injective,
    Finset.card_univ, AddChar.card_eq, ZMod.card 11]

/-- Out-of-span witness: pullback of the `ZMod 23` generator. -/
theorem sndChar482_notMem_span :
    sndChar482 psi23_482 ∉ spanChars268 gamma482 := by
  intro hmem
  rw [mem_spanChars268] at hmem
  have h1 := hmem (0, 1) (by rw [mem_coordKer482])
  rw [sndChar482_apply, psi23_482_apply] at h1
  rw [ZMod.val_one'' (show (23 : ℕ) ≠ 1 by norm_num)] at h1
  have hdvd : (23 : ℕ) ∣ 1 :=
    (zeta23_482_prim.pow_eq_one_iff_dvd 1).mp h1
  norm_num at hdvd

theorem outspan482_nonempty :
    (Finset.univ.filter
      (fun χ : AddChar G482 ℂ => χ ∉ spanChars268 gamma482)).Nonempty :=
  ⟨sndChar482 psi23_482,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, sndChar482_notMem_span⟩⟩

/-! ## §5. Relative coefficients on the counterexample data -/

theorem rel_W482_of_span {χ : AddChar G482 ℂ} (hχ : χ ∈ spanChars268 gamma482) :
    relCoeff264 W482 χ = 1 := by
  rw [span482_eq_image] at hχ
  obtain ⟨χ1, -, rfl⟩ := Finset.mem_image.mp hχ
  rw [relCoeff264_apply442 W482_nonempty, card_W482]
  simp only [W482, Finset.sum_product, Finset.sum_singleton,
    fstChar482_apply]
  simp [card_QR23_482]

theorem rel_T482_of_span {χ : AddChar G482 ℂ} (hχ : χ ∈ spanChars268 gamma482) :
    relCoeff264 T482 χ = 1 :=
  rel_W482_of_span hχ

theorem rel_X482_of_span {χ : AddChar G482 ℂ} (hχ : χ ∈ spanChars268 gamma482) :
    relCoeff264 X482 χ = 1 := by
  rw [span482_eq_image] at hχ
  obtain ⟨χ1, -, rfl⟩ := Finset.mem_image.mp hχ
  rw [relCoeff264_apply442 X482_nonempty, card_X482]
  simp only [X482, Finset.sum_product, Finset.sum_singleton,
    fstChar482_apply]
  simp [card_QR23_482]

theorem term482_eq_one_of_span {χ : AddChar G482 ℂ}
    (hχ : χ ∈ spanChars268 gamma482) :
    term448 W482 X482 T482 χ = 1 := by
  unfold term448
  rw [rel_W482_of_span hχ, rel_X482_of_span hχ, rel_T482_of_span hχ]
  simp

/-- **`inSum482 = 10`:** every span term is `1` and `|span ∖ {0}| = 10`. -/
theorem inSum482_eq : inSum448 gamma482 W482 X482 T482 = 10 := by
  unfold inSum448
  have h0mem : (0 : AddChar G482 ℂ) ∈ spanChars268 gamma482 := by
    rw [mem_spanChars268]
    intro y _
    simp
  have hcard : ((spanChars268 gamma482).erase 0).card = 10 := by
    rw [Finset.card_erase_of_mem h0mem, card_span482]
  rw [Finset.sum_congr rfl (fun χ hχ => term482_eq_one_of_span
    (Finset.mem_of_mem_erase hχ))]
  rw [Finset.sum_const, hcard]
  simp

/-- **Pointwise row value:** for every `x∈T=W`, exactly `5` of the `11`
values `y∈X'` satisfy `x+y∈W` (difference-set count `λ=5` at the
nonzero second coordinates in `Q`), so
`g(x) = (5·(11/23)⁻¹)/11 = 115/121 < 1-1/9216`. -/
theorem row482_eq {x : G482} (hx : x ∈ T482) :
    (∑ y ∈ X482, if x + y ∈ W482 then
      (((W482.card : ℝ) / (B482.card : ℝ))⁻¹) else 0) /
      ((X482.card : ℝ)) = 115 / 121 := by
  have hfiltercard : ((X482.filter (fun y => x + y ∈ W482)).card = 5) := by
    have hall : ∀ z ∈ T482,
        ((X482.filter (fun y => z + y ∈ W482)).card = 5) := by decide
    exact hall x hx
  have hsum : (∑ y ∈ X482, if x + y ∈ W482 then
        (((W482.card : ℝ) / (B482.card : ℝ))⁻¹) else 0) =
      5 * (((11 : ℝ) / 23)⁻¹) := by
    rw [← Finset.sum_filter, Finset.sum_const, hfiltercard,
      card_W482, card_B482]
    simp [nsmul_eq_mul]
  rw [hsum, card_X482]
  norm_num

/-- **Pair count:** `#{(x,y)∈T×X' : x+y∈W} = 55` (`11` rows `×5`). -/
theorem pairCount482 :
    ((T482 ×ˢ X482).filter (fun p => p.1 + p.2 ∈ W482)).card = 55 := by
  decide

/-- **Scaled discrepancy = `1265/121`** (pair count `55`). -/
theorem scaledDisc482 :
    scaledDisc455 B482 W482 X482 T482 = 1265 / 121 := by
  have hsum : (∑ x ∈ T482, ∑ y ∈ X482,
        if x + y ∈ W482 then ((W482.card : ℝ) / (B482.card : ℝ))⁻¹ else 0) =
      55 * (((11 : ℝ) / 23)⁻¹) := by
    rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const,
      pairCount482, card_W482, card_B482]
    simp [nsmul_eq_mul]
  unfold scaledDisc455 discNorm442
  rw [hsum, card_T482, card_X482]
  have hG : ((Fintype.card G482 : ℝ)) = 253 := by
    simp [G482, Fintype.card_prod, ZMod.card]
  rw [hG, card_B482]
  norm_num

theorem dev482 : (1 : ℝ) + 9 ≤ scaledDisc455 B482 W482 X482 T482 := by
  rw [scaledDisc482]
  norm_num

/-! ## §6. Paley difference set: `‖rel_Q η‖² = 6/121` for `η ≠ 0` -/

theorem relQR23_482_norm_sq {η : AddChar (ZMod 23) ℂ} (hη : η ≠ 0) :
    ‖relCoeff264 QR23_482 η‖ ^ 2 = 6 / 121 := by
  classical
  set S : ℂ := ∑ r ∈ QR23_482, (starRingEnd ℂ) (η r) with hSdef
  have hrel : relCoeff264 QR23_482 η = ((11 : ℂ))⁻¹ * S := by
    rw [relCoeff264_apply442 QR23_482_nonempty, card_QR23_482]
    rfl
  have hconjS : (starRingEnd ℂ) S = ∑ s ∈ QR23_482, η s := by
    rw [hSdef, map_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp
  have hterm : ∀ r ∈ QR23_482, ∀ s ∈ QR23_482,
      (starRingEnd ℂ) (η r) * η s = η (s - r) := by
    intro r _ s _
    rw [AddChar.map_sub_eq_div, div_eq_inv_mul, AddChar.inv_apply_eq_conj]
  have hprod1 : S * (starRingEnd ℂ) S =
      ∑ p ∈ QR23_482 ×ˢ QR23_482, η (p.2 - p.1) := by
    rw [hSdef, hconjS, Finset.sum_mul_sum]
    rw [← Finset.sum_product']
    apply Finset.sum_congr rfl
    rintro ⟨r, s⟩ hps
    simp only [Finset.mem_product] at hps
    exact hterm r hps.1 s hps.2
  have hprod2 : (∑ p ∈ QR23_482 ×ˢ QR23_482, η (p.2 - p.1)) = 6 := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := QR23_482 ×ˢ QR23_482) (t := (Finset.univ : Finset (ZMod 23)))
      (g := fun p => p.2 - p.1)
      (fun p _ => Finset.mem_univ _)]
    have hinner : ∀ d : ZMod 23,
        (∑ p ∈ (QR23_482 ×ˢ QR23_482).filter (fun p => p.2 - p.1 = d),
          η (p.2 - p.1)) =
          ((if d = 0 then (11 : ℂ) else 5) * η d) := by
      intro d
      have hconst : ∀ p ∈ (QR23_482 ×ˢ QR23_482).filter
          (fun p => p.2 - p.1 = d), η (p.2 - p.1) = η d := by
        intro p hp
        simp only [Finset.mem_filter] at hp
        rw [hp.2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, diffCount23_482 d]
      by_cases hd : d = 0 <;> simp [hd, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun d _ => hinner d)]
    have hsumη : (∑ d : ZMod 23, η d) = 0 :=
      AddChar.sum_eq_zero_iff_ne_zero.mpr hη
    have herase : (∑ d ∈ (Finset.univ : Finset (ZMod 23)).erase 0, η d) = -1 := by
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod 23)) η
        (Finset.mem_univ 0)
      rw [hsumη] at hsplit
      simp only [AddChar.map_zero_eq_one] at hsplit
      linear_combination hsplit
    rw [← Finset.add_sum_erase (Finset.univ : Finset (ZMod 23))
      (fun d => (if d = 0 then (11 : ℂ) else 5) * η d) (Finset.mem_univ 0)]
    have h0 : ((if (0 : ZMod 23) = 0 then (11 : ℂ) else 5) * η 0) = 11 := by
      simp
    have herase2 : (∑ d ∈ (Finset.univ : Finset (ZMod 23)).erase 0,
        (if d = 0 then (11 : ℂ) else 5) * η d) =
        5 * ∑ d ∈ (Finset.univ : Finset (ZMod 23)).erase 0, η d := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.mem_erase] at hd
      simp [hd.1]
    rw [h0, herase2, herase]
    norm_num
  have hprod : S * (starRingEnd ℂ) S = 6 := hprod1.trans hprod2
  have hnormSq : Complex.normSq S = 6 := by
    have h : ((Complex.normSq S : ℝ) : ℂ) = 6 := by
      rw [← Complex.mul_conj]
      exact hprod
    exact_mod_cast h
  have hS2 : ‖S‖ ^ 2 = 6 := by
    rw [Complex.sq_norm, hnormSq]
  rw [hrel, norm_mul]
  have h11 : ‖((11 : ℂ))⁻¹‖ = 1 / 11 := by norm_num
  rw [h11, mul_pow, hS2]
  norm_num

/-! ## §7. Active characters: `‖rel_W χ‖² = 6/121` -/

theorem norm_rel_W482_sq_of_active {χ : AddChar G482 ℂ}
    (hact : ∃ y ∈ coordKer gamma482, χ y ≠ 1) :
    ‖relCoeff264 W482 χ‖ ^ 2 = 6 / 121 := by
  obtain ⟨⟨p, q⟩, hy, hχne⟩ := hact
  rw [mem_coordKer482] at hy
  subst hy
  -- the second-factor character `η (r) = χ (0, r)`
  set η : AddChar (ZMod 23) ℂ :=
    χ.compAddMonoidHom (AddMonoidHom.inr (ZMod 11) (ZMod 23)) with hηdef
  have hηapply : ∀ r : ZMod 23, η r = χ (0, r) := fun r => rfl
  have hη : η ≠ 0 := by
    intro hη0
    apply hχne
    rw [← hηapply q, hη0]
    simp
  have hrelW : relCoeff264 W482 χ = relCoeff264 QR23_482 η := by
    rw [relCoeff264_apply442 W482_nonempty, relCoeff264_apply442 QR23_482_nonempty,
      card_W482, card_QR23_482]
    congr 1
  rw [hrelW]
  exact relQR23_482_norm_sq hη

/-! ## §8. Main theorem and the sharp-bound caveat -/

/-- **Sharp-bound caveat:** the counterexample datum does *not*
satisfy `‖inSum448‖ ≤ εs/2` at `εs=9` (`10 ≤ 9/2` is false).
The sharp tree form (`OutSpanDev452`: `η ≤ (εu/2)√(α_{X'}δB)`
with `‖inSum‖ ≤ η·(|G|/√(|T||X'|))`, `εu` unscaled) is
algebraically `‖inSum‖ ≤ εs/2` in scaled units here, since
`√(α_{X'}δB)·(|G|/√(|T||X'|)) = |G|/|B|` and `εu/α_B = εs`.
Hence `ProdCond482`'s refutation uses the prompt-simplified
(multiplied) in-span bound only; see the `.md` report. -/
theorem inSum482_not_le_half :
    ¬ ‖inSum448 gamma482 W482 X482 T482‖ ≤ (9 : ℝ) / 2 := by
  rw [inSum482_eq]
  norm_num

/-- **Size ratios at the datum:** `|T|/|W| = 1`, in particular
`≥ 1/20` and `≥ 1/100` (the search-strengthened carrier ratios),
and `≥ (η/k)|W|` at `k=1`. -/
theorem card_ratio482 :
    (1 / 20 : ℝ) * (W482.card : ℝ) ≤ (T482.card : ℝ) ∧
    (1 / 100 : ℝ) * (W482.card : ℝ) ≤ (T482.card : ℝ) := by
  rw [card_W482, card_T482]
  norm_num

/-- **`ProdCond482` is false.**  At the §2–§7 data every prompt
produced hypothesis holds (`ρ=1/2≤2`, regular, `W,X'⊆B`, `T=W⊆W`,
`|T|/|W|=1`, rows `g(x)=115/121<1-1/9216` on `T`,
`1+9 ≤ D̃=1265/121`, prompt in-span bound
`‖inSum‖=10 ≤ (9/2)(253/11)=207/2`, out-of-span characters exist),
but every active `χ` has `‖rel_Wχ‖²=6/121<1/16
=min(1/16,(1/1024)·9²·1)`, contradicting the claimed bound. -/
theorem not_prodCond482 : ¬ ProdCond482 (G := G482) := by
  intro hAlpha
  have hWsub : W482 ⊆ bohrSet (Finset.univ.image gamma482) (1 / 2) := by
    rw [bohr482_half]
    intro x hx
    obtain ⟨p, q⟩ := x
    simp only [W482, Finset.mem_product, Finset.mem_singleton] at hx
    simp [B482, hx.1]
  have hXsub : X482 ⊆ bohrSet (Finset.univ.image gamma482) (1 / 2) := by
    rw [bohr482_half]
    intro x hx
    obtain ⟨p, q⟩ := x
    simp only [X482, Finset.mem_product, Finset.mem_singleton] at hx
    simp [B482, hx.1]
  have hTW : T482 ⊆ W482 := Finset.Subset.refl _
  have hrow : ∀ x ∈ T482,
      (∑ y ∈ X482, if x + y ∈ W482 then
        (((W482.card : ℝ) /
          ((bohrSet (Finset.univ.image gamma482) (1 / 2)).card : ℝ))⁻¹)
        else 0) / ((X482.card : ℝ)) <
        1 - 1 / (9216 * ((1 : ℕ) : ℝ) ^ 2) := by
    intro x hx
    have h := row482_eq hx
    rw [bohr482_half, h]
    norm_num
  have hdev : (1 : ℝ) + 9 ≤
      scaledDisc455 (bohrSet (Finset.univ.image gamma482) (1 / 2))
        W482 X482 T482 := by
    rw [bohr482_half]
    exact dev482
  have hin : ‖inSum448 gamma482 W482 X482 T482‖ ≤ (9 : ℝ) / 2 *
      (((Fintype.card G482 : ℝ)) /
        Real.sqrt ((T482.card : ℝ) * (X482.card : ℝ))) := by
    have hG : ((Fintype.card G482 : ℝ)) = 253 := by
      simp [G482, Fintype.card_prod, ZMod.card]
    have hT : ((T482.card : ℝ)) = 11 := by
      rw [card_T482]; norm_num
    have hX : ((X482.card : ℝ)) = 11 := by
      rw [card_X482]; norm_num
    have hsqrt : Real.sqrt ((11 : ℝ) * (11 : ℝ)) = 11 := by
      rw [Real.sqrt_mul_self (by norm_num)]
    rw [inSum482_eq, hT, hX, hG, hsqrt]
    norm_num
  obtain ⟨χ, hact, hbound⟩ :=
    hAlpha gamma482 (ρ := 1 / 2) (εs := 9) (k := 1) (by norm_num)
      (by norm_num) (by norm_num)
      regular482 (by rw [card_image_gamma482]; norm_num)
      W482_nonempty X482_nonempty T482_nonempty hWsub hXsub hTW
      (by rw [card_W482, card_T482]; norm_num) hrow
      (by norm_num) outspan482_nonempty hdev hin
  have hrel2 : ‖relCoeff264 W482 χ‖ ^ 2 = 6 / 121 :=
    norm_rel_W482_sq_of_active hact
  rw [bohr482_half, card_B482, card_W482, card_X482] at hbound
  have hbound16 : (1 / 16 : ℝ) ≤ ‖relCoeff264 W482 χ‖ ^ 2 := by
    have hterm : (1 / 16 : ℝ) ≤ (1 / 1024) * (9 : ℝ) ^ 2 *
        ((((11 : ℕ) : ℝ) / ((23 : ℕ) : ℝ)) /
          (((11 : ℕ) : ℝ) / ((23 : ℕ) : ℝ))) := by norm_num
    rw [min_eq_left hterm] at hbound
    exact hbound
  rw [hrel2] at hbound16
  norm_num at hbound16

end

#print axioms inSum482_eq
#print axioms scaledDisc482
#print axioms row482_eq
#print axioms relQR23_482_norm_sq
#print axioms norm_rel_W482_sq_of_active
#print axioms not_prodCond482

end Erdos787Analytic.Sub485Prodcond
