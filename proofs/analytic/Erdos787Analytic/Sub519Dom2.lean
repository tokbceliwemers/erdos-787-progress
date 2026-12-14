import Erdos787Analytic.Sub515Dom
import Erdos787Analytic.Sub436Prefix435

/-!
# Sub489 — same-centre Dom438 scales modulo ROW489/MOM489, and ROW489 from Dens489

Scratch only: `C:\Temp\opencode\sub489_dom2.lean` (+ `.md`).
Namespace `Erdos787Analytic.Sub519Dom2`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub489_dom2.lean`. No `lake build`, no `sorry`.
Never edit `proofs/`.

## Fix relative to Sub515 (independent shifts)

Sub515Dom builds pieces `X'_j = S ∩ (x_j + B)` with *independent* shifts
`x_j`.  The Row test then faces a support obstruction: for `x ∈ X'_i`,
`y ∈ X'_j` with far-apart shifts, `x + y` lives near `x_i + x_j` while
`W_i = 2·X'_i` lives near `2·x_i`; the overlap is negligible and
`rowMean ≈ 0` (Row488 obstruction).  Here all pieces share **one centre**
(one good shift `x0`):

`X0 := S ∩ (x0 + B)`,  `W0 := 2·X0` (doubles image),  `γ0 := |W0| / |B|`,
`X' := const X0`, `W := const W0`, `γ := const γ0`, `m := |X0|`.

Then every pair `(i,j)`, `i < j`, sees the *same* kernel
`f0 x y = 1_{W0}(x+y) / γ0` on `X0 × X0`, and the Sub441 `two_sided438`
tests (Row/C2/G2k for `kernel455`, via Sub457 `terminal_Z455`) collapse to
single-kernel statements about `(X0, W0, γ0)`.

## What is proved

* §1 (hyps): `Row489` = pointwise Row test for the single kernel:
  `∀ x : ↥X0, 1 - 1/(9216 k²) ≤ 𝔼_y f0 x y` (no trimming needed), and
  `Mom489` = C2/G2k grid bounds for `f0kernel489` with some even `p ≥ 2`,
  `((4·(2/α))^k)^3 ≤ 2^p` (the `Bnd = 2/α` form of Sub515 `EquipDom488`).
* §2 (unconditional fields, reused from Sub515): a good shift `x0` exists
  (`exists_good_shift489`, from Sub515 `good488_card_ge` first moment:
  `#{t : dens_S(t) ≥ α/2} ≥ |S|/2 > 0`); for such an `x0`,
  `γ0 = |X0|/|B| = dens_S(x0+B) ∈ [α/2, 1]` (doubling injective for odd
  `N`: `|W0| = |X0|`), hence `γ0 ≥ α²/2`, `γ0 ≥ exp(-C442g·H442 k)`;
  volume floors `Vol438 1000000` and the `608000·H²` floor from Sub515
  `bohr488_card_ge`/`exp_bound488` with `m = |X0| ≥ α|B|/2`.
* §3 (conditional main theorem): `sameCentre_dom489`: modulo
  `Row489`+`Mom489` at a good `x0`, the const families satisfy **all**
  `Dom438` fields, `Z438 ≥ 2^{-k}` (Sub457 `terminal_Z455` after the
  defeq transport `kernel455 (const·) (const·) (const·) i j = f0kernel489`),
  and `Dom438` itself (Sub440 `dom438_arith`).  Corollary:
  `config489_of_sameCentre` (Sub440 `config438_of_count`).
* §4 (Row from equidistribution): `Dens489` is the precise
  equidistribution package for `(X0, W0)` at piece `P` (intended:
  `P = Bohr(Γ, ρ/2)`, centres `C2 = 2x0 + Bohr(Γ, 2ρ)`; `coverage489`
  proves `x + y ∈ C2` for `x,y ∈ X0`):
  (marg) `∀ c ∈ C2, γ0(1-ε)|P| ≤ |{t ∈ P : c + t ∈ W0}|`;
  (corr) `∀ x ∈ X0, Σ_{t∈P} rowCount(x+t) ≤ |P|·(rowCount(x) + εγ0|X0|)`,
  where `rowCount(c) = #{y ∈ X0 : c + y ∈ W0}`.
  Proved: `avg_rowCount489` — (marg) alone gives, by exact double
  counting, `γ0(1-ε)|X0||P| ≤ Σ_{t∈P} rowCount(x+t)` (averaged Row);
  and `row489_of_dens489` — (marg)+(corr) with `2ε ≤ 1/(9216k²)` give
  pointwise `ROW489` via `row489_of_count489`
  (`weightedExpect = rowCount/(|X0|γ0)`).
  **Flag (honest):** marginal equidistribution alone does *not* imply
  pointwise Row (it gives only the `P`-average above; translating by
  `t ∈ P` decorrelates a density-`γ0` set).  The (corr) clause is the
  correlation input — the sampler/Fourier content (Sub511 smoothed
  density + Sub504 out-span vanishing + fibre control), whose derivation
  is separate (agent E territory).  `DefectAvg489` states the sampler-form
  `S`-marginal precisely; see the `.md` for the derivation sketch and for
  why `MOM489` is taken as a hypothesis.

## Corrections / flags inherited from Sub515

* `γ0 = |W0|/|B|` (density of the doubles in the carrier), not the Bohr
  radius `ρ`; with `|W0| = |X0|` (odd `N`) this is `dens_S(x0+B) ∈ [α/2,1]`.
* The good shift is in `ZMod N`, not proved in `S` (only `X0 ⊆ S` is needed).
* Volume floor constant `C1 = 1000000` (Sub515 §1), weaker than
  `Terminal455`'s `Cinit452 = 20001` floor — the known Sub460 deficit.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub440Config
open Erdos787Analytic.Sub447Scales
open Erdos787Analytic.Sub457Iter
open Erdos787Analytic.Sub515Dom
open Erdos787Analytic.Sub437Scaled435

namespace Erdos787Analytic.Sub519Dom2

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! ## §0. Same-centre definitions -/

/-- Doubles of a piece: `W0 = 2·X0` (doubling image). -/
noncomputable def W0of {N : ℕ} (X0 : Finset (ZMod N)) : Finset (ZMod N) :=
  X0.image (fun z => z + z)

/-- Normalising density `γ0 = |W0| / |B|` (Sub515 corrected form). -/
noncomputable def gamma0of {N : ℕ} (B X0 : Finset (ZMod N)) : ℝ :=
  ((W0of X0).card : ℝ) / (B.card : ℝ)

/-- The single same-centre kernel `f0 x y = 1_{W0}(x+y) / γ0` on `X0 × X0`. -/
noncomputable def f0kernel489 {N : ℕ} (X0 W0 : Finset (ZMod N)) (γ0 : ℝ) :
    ↥X0 → ↥X0 → ℝ :=
  fun x y => if (x : ZMod N) + (y : ZMod N) ∈ W0 then γ0⁻¹ else 0

/-- Row count at centre `c`: `#{y ∈ X0 : c + y ∈ W0}`. -/
noncomputable def rowCount489 {N : ℕ} (X0 W0 : Finset (ZMod N)) (c : ZMod N) : ℕ :=
  (X0.filter (fun y => c + y ∈ W0)).card

/-- **ROW489** (hypothesis): pointwise Row test for the single kernel,
`∀ x ∈ X0`, `rowMean(x) = 𝔼_{y∈X0} 1_{W0}(x+y)/γ0 ≥ 1 - 1/(9216k²)`
(the Sub441 `two_sided438` Row bound at `d = 9216k²`, no trimming). -/
def Row489 (k : ℕ) {N : ℕ} (X0 W0 : Finset (ZMod N)) (γ0 : ℝ) : Prop :=
  ∀ x : ↥X0, 1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
    weightedExpect uniformWeight (f0kernel489 X0 W0 γ0 x)

/-- **MOM489** (hypothesis): C2/G2k grid bounds for the single kernel
`f0kernel489`, at some even `p ≥ 2` with `((4·(2/α))^k)^3 ≤ 2^p`
(exactly the Sub441 `two_sided438` C2/G2k forms, `Bnd = 2/α`). -/
def Mom489 (k : ℕ) {N : ℕ} (X0 W0 : Finset (ZMod N)) (γ0 α : ℝ) : Prop :=
  ∃ p : ℕ, 2 ≤ p ∧ Even p ∧ ((4 * (2 / α)) ^ k) ^ 3 ≤ (2 : ℝ) ^ p ∧
    uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1))
      (f0kernel489 X0 W0 γ0) ≤ (2 : ℝ) ^ (p + 1) ∧
    uniformGridRawMoment (2 * k) (k * p)
      (f0kernel489 X0 W0 γ0) ≤ (2 : ℝ) ^ (k * p)

/-- **Dens489** (equidistribution package for `(X0, W0)`): piece `P`
(intended `Bohr(Γ, ρ/2)`), centre region `C2` (intended
`2x0 + Bohr(Γ, 2ρ)`), relative error `ε`.
Clause (marg): `W0` has density `≥ γ0(1-ε)` in every translate `c + P`,
`c ∈ C2` (counted as `#{t ∈ P : c + t ∈ W0}`).
Clause (corr): the `P`-average of `rowCount` at `x` is dominated by
`rowCount(x)` up to `εγ0|X0|` — the correlation clause (sampler/Fourier
content; see header flag).  Marginal alone gives averaged Row
(`avg_rowCount489`); (marg)+(corr) give pointwise ROW489
(`row489_of_dens489`). -/
def Dens489 {N : ℕ} (X0 W0 P C2 : Finset (ZMod N)) (γ0 ε : ℝ) : Prop :=
  (∀ c ∈ C2, γ0 * (1 - ε) * (P.card : ℝ) ≤
    ((P.filter (fun t => c + t ∈ W0)).card : ℝ)) ∧
  (∀ x ∈ X0, (∑ t ∈ P, (rowCount489 X0 W0 (x + t) : ℝ)) ≤
    (P.card : ℝ) * ((rowCount489 X0 W0 x : ℝ) + ε * γ0 * (X0.card : ℝ)))

/-- **DefectAvg489** (sampler-form statement, for the separate derivation):
`S` has density `α(1±ε)` in every translate `c + P`, `c ∈ C` (intended
`P = Bohr(Γ'', ρ'')`, `C` a Bohr region).  This is the shape delivered by
Sub511 `DefectAvg486` (smoothed `1_S * 1_L ≈ α` on a spectral Bohr set);
deriving `Dens489` from it (halving bijection `z ↦ 2z - c`, overlap
`|(x0+B) ∩ (c+P)/2| ≥ (1-O(|Γ|ρ))|P|` by regularity, absorbed in `ε`)
is the separate sampler step — see the `.md` sketch. -/
def DefectAvg489 {N : ℕ} (S P C : Finset (ZMod N)) (α ε : ℝ) : Prop :=
  ∀ c ∈ C, α * (1 - ε) * (P.card : ℝ) ≤
      ((P.filter (fun t => c + t ∈ S)).card : ℝ) ∧
    ((P.filter (fun t => c + t ∈ S)).card : ℝ) ≤
      α * (1 + ε) * (P.card : ℝ)

/-! ## §1. Good shift (unconditional, from Sub515 first moment) -/

/-- **Existence of one good shift** (same-centre needs only one):
Sub515 `good488_card_ge` gives `≥ |S|/2 > 0` shifts with
`dens_S(t) ∈ [α/2, 1]`; pick any. -/
theorem exists_good_shift489 {N : ℕ} [NeZero N] {S B : Finset (ZMod N)}
    (hSne : S.Nonempty) (hBne : B.Nonempty) :
    ∃ x0 : ZMod N, alpha488 S / 2 ≤ dens488 S B x0 ∧ dens488 S B x0 ≤ 1 := by
  have hcard := good488_card_ge hSne hBne
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hSne
  have hposR : (0 : ℝ) < ((good488 S B).card : ℝ) :=
    lt_of_lt_of_le (by linarith) hcard
  have hposN : 0 < (good488 S B).card := by exact_mod_cast hposR
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hposN
  exact ⟨x0, good488_spec hx0⟩

/-- `|W0| = |X0|` for odd `N` (doubling injective). -/
theorem W0of_card489 {N : ℕ} (hNodd : Odd N) (X0 : Finset (ZMod N)) :
    (W0of X0).card = X0.card :=
  Finset.card_image_of_injective _ (injective_add_self_of_odd hNodd)

/-! ## §2. Row mean = rowCount / (|X0|·γ0), and ROW489 from counts -/

/-- The uniform Row mean over `↥X0` is the row count normalised:
`𝔼_y f0 x y = rowCount(x) / (|X0| · γ0)`. -/
theorem weightedExpect_f0kernel489 {N : ℕ} {X0 W0 : Finset (ZMod N)} {γ0 : ℝ}
    (hX0 : X0.Nonempty) (x : ↥X0) :
    weightedExpect uniformWeight (f0kernel489 X0 W0 γ0 x) =
      (rowCount489 X0 W0 (x : ZMod N) : ℝ) / ((X0.card : ℝ) * γ0) := by
  classical
  have hcardR : (0 : ℝ) < (X0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX0
  have hsum : (∑ y : ↥X0, (if (x : ZMod N) + (y : ZMod N) ∈ W0 then γ0⁻¹ else 0)) =
      ∑ y ∈ X0, (if (x : ZMod N) + y ∈ W0 then γ0⁻¹ else 0) :=
    Finset.sum_coe_sort X0 (fun z => if (x : ZMod N) + z ∈ W0 then γ0⁻¹ else 0)
  calc weightedExpect uniformWeight (f0kernel489 X0 W0 γ0 x)
      = (1 / (X0.card : ℝ)) *
          ∑ y : ↥X0, (if (x : ZMod N) + (y : ZMod N) ∈ W0 then γ0⁻¹ else 0) := by
        unfold weightedExpect f0kernel489 uniformWeight
        rw [← Finset.mul_sum, Fintype.card_coe]
    _ = (1 / (X0.card : ℝ)) *
          ∑ y ∈ X0, (if (x : ZMod N) + y ∈ W0 then γ0⁻¹ else 0) := by rw [hsum]
    _ = (1 / (X0.card : ℝ)) * ((rowCount489 X0 W0 (x : ZMod N) : ℝ) * γ0⁻¹) := by
        congr 1
        unfold rowCount489
        rw [← Finset.sum_filter]
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (rowCount489 X0 W0 (x : ZMod N) : ℝ) / ((X0.card : ℝ) * γ0) := by
        simp only [div_eq_mul_inv, mul_inv, one_mul]
        ring

/-- **ROW489 from the row-count lower bound** (pointwise, no trim):
if `rowCount(x) ≥ γ0(1-1/d)|X0|` for all `x ∈ X0` then ROW489. -/
theorem row489_of_count489 {k N : ℕ} {X0 W0 : Finset (ZMod N)} {γ0 : ℝ}
    (hX0 : X0.Nonempty) (hγ0 : 0 < γ0)
    (hcount : ∀ x ∈ X0, γ0 * (1 - 1 / (9216 * (k : ℝ) ^ 2)) * (X0.card : ℝ) ≤
      (rowCount489 X0 W0 x : ℝ)) :
    Row489 k X0 W0 γ0 := by
  intro x
  have hcardR : (0 : ℝ) < (X0.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hX0
  rw [weightedExpect_f0kernel489 hX0 x,
    le_div_iff₀ (mul_pos hcardR hγ0)]
  have he : (1 - 1 / (9216 * (k : ℝ) ^ 2)) * ((X0.card : ℝ) * γ0) =
      γ0 * (1 - 1 / (9216 * (k : ℝ) ^ 2)) * (X0.card : ℝ) := by ring
  rw [he]
  exact hcount (x : ZMod N) x.2

/-! ## §3. Averaged Row from the marginal clause (exact double counting) -/

/-- **Averaged Row from Dens489.marg** (double counting, no Fourier):
if `W0` has density `≥ γ0(1-ε)` in every translate `c + P`, `c ∈ C2`,
and `x + y ∈ C2` for all `y ∈ X0`, then
`γ0(1-ε)|X0||P| ≤ Σ_{t∈P} rowCount(x+t)`, i.e. the `P`-average of the
row count at translates of `x` is `≥ γ0(1-ε)|X0|`. -/
theorem avg_rowCount489 {N : ℕ} {X0 W0 P C2 : Finset (ZMod N)} {γ0 ε : ℝ}
    (hmarg : ∀ c ∈ C2, γ0 * (1 - ε) * (P.card : ℝ) ≤
      ((P.filter (fun t => c + t ∈ W0)).card : ℝ))
    {x : ZMod N} (hcov : ∀ y ∈ X0, x + y ∈ C2) :
    γ0 * (1 - ε) * (X0.card : ℝ) * (P.card : ℝ) ≤
      ∑ t ∈ P, (rowCount489 X0 W0 (x + t) : ℝ) := by
  classical
  have hswap : (∑ t ∈ P, (rowCount489 X0 W0 (x + t) : ℝ)) =
      ∑ y ∈ X0, ((P.filter (fun t => (x + y) + t ∈ W0)).card : ℝ) := by
    have step1 : ∀ t ∈ P, (rowCount489 X0 W0 (x + t) : ℝ) =
        ∑ y ∈ X0, (if x + t + y ∈ W0 then (1 : ℝ) else 0) := by
      intro t _
      unfold rowCount489
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [Finset.sum_congr rfl step1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro t _
    rw [show x + t + y = (x + y) + t from by abel]
  rw [hswap]
  calc γ0 * (1 - ε) * (X0.card : ℝ) * (P.card : ℝ)
      = ∑ _y ∈ X0, γ0 * (1 - ε) * (P.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ ∑ y ∈ X0, ((P.filter (fun t => (x + y) + t ∈ W0)).card : ℝ) :=
        Finset.sum_le_sum fun y hy => hmarg (x + y) (hcov y hy)

/-- **ROW489 from Dens489** ((marg)+(corr), `2ε ≤ 1/(9216k²)`):
averaged Row (`avg_rowCount489`) + correlation domination (Dens489.corr)
give `rowCount(x) ≥ γ0(1-2ε)|X0| ≥ γ0(1-1/d)|X0|` pointwise, hence
ROW489 by `row489_of_count489`. -/
theorem row489_of_dens489 {k N : ℕ} {X0 W0 P C2 : Finset (ZMod N)} {γ0 ε : ℝ}
    (hDens : Dens489 X0 W0 P C2 γ0 ε) (hP : P.Nonempty)
    (hcov : ∀ x ∈ X0, ∀ y ∈ X0, x + y ∈ C2)
    (hX0 : X0.Nonempty) (hγ0 : 0 < γ0)
    (hε : 2 * ε ≤ 1 / (9216 * (k : ℝ) ^ 2)) :
    Row489 k X0 W0 γ0 := by
  classical
  have hPposR : (0 : ℝ) < (P.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hP
  apply row489_of_count489 hX0 hγ0
  intro x hx
  have havg := avg_rowCount489 hDens.1 (x := x) (fun y hy => hcov x hx y hy)
  have hcorr := hDens.2 x hx
  have hle : γ0 * (1 - ε) * (X0.card : ℝ) ≤
      (rowCount489 X0 W0 x : ℝ) + ε * γ0 * (X0.card : ℝ) := by
    apply le_of_mul_le_mul_left (a := (P.card : ℝ)) _ hPposR
    calc (P.card : ℝ) * (γ0 * (1 - ε) * (X0.card : ℝ))
        = γ0 * (1 - ε) * (X0.card : ℝ) * (P.card : ℝ) := by ring
      _ ≤ ∑ t ∈ P, (rowCount489 X0 W0 (x + t) : ℝ) := havg
      _ ≤ (P.card : ℝ) * ((rowCount489 X0 W0 x : ℝ) + ε * γ0 * (X0.card : ℝ)) :=
          hcorr
  have hGnn : (0 : ℝ) ≤ γ0 * (X0.card : ℝ) :=
    mul_nonneg hγ0.le (Nat.cast_nonneg _)
  have hprod : γ0 * (X0.card : ℝ) * (2 * ε) ≤
      γ0 * (X0.card : ℝ) * (1 / (9216 * (k : ℝ) ^ 2)) :=
    mul_le_mul_of_nonneg_left hε hGnn
  have e1 : γ0 * (1 - ε) * (X0.card : ℝ) =
      γ0 * (X0.card : ℝ) - γ0 * (X0.card : ℝ) * ε := by ring
  have e2 : γ0 * (1 - 1 / (9216 * (k : ℝ) ^ 2)) * (X0.card : ℝ) =
      γ0 * (X0.card : ℝ) - γ0 * (X0.card : ℝ) * (1 / (9216 * (k : ℝ) ^ 2)) := by ring
  have e3 : ε * γ0 * (X0.card : ℝ) = γ0 * (X0.card : ℝ) * ε := by ring
  rw [e2]
  rw [e1, e3] at hle
  linarith [hle, hprod]

/-- Centre coverage at the intended instantiation: for
`X0 = S ∩ (x0 + Bohr(Γ,ρ))` and `C2 = 2x0 + Bohr(Γ, ρ+ρ)`,
`x + y ∈ C2` for all `x, y ∈ X0` (since
`x + y - 2x0 = (x-x0) + (y-x0) ∈ Bohr(Γ,ρ)+Bohr(Γ,ρ) ⊆ Bohr(Γ,2ρ)`,
`add_mem_bohrSet`). -/
theorem coverage489 {N : ℕ} [NeZero N] {S : Finset (ZMod N)}
    {Γ : Finset (AddChar (ZMod N) ℂ)} {ρ : ℝ} {x0 : ZMod N} :
    ∀ x ∈ piece488 S (bohrSet Γ ρ) x0, ∀ y ∈ piece488 S (bohrSet Γ ρ) x0,
      x + y ∈ (bohrSet Γ (ρ + ρ)).image (fun w => (x0 + x0) + w) := by
  intro x hx y hy
  have hxB : x - x0 ∈ bohrSet Γ ρ := (mem_piece488.mp hx).2
  have hyB : y - x0 ∈ bohrSet Γ ρ := (mem_piece488.mp hy).2
  refine Finset.mem_image.mpr ⟨(x - x0) + (y - x0), add_mem_bohrSet hxB hyB, ?_⟩
  show (x0 + x0) + ((x - x0) + (y - x0)) = x + y
  abel

/-! ## §4. Same-centre Dom438 + Z438 modulo ROW489/MOM489 -/

/-- **Same-centre paired Dom438 scales modulo ROW489/MOM489.**
One good shift `x0` (`dens_S(x0+B) ∈ [α/2,1]`, `B = Bohr(Γ,ρ488 k)`);
`X0 = piece488 S B x0`, `W0 = 2·X0`, `γ0 = |W0|/|B|`, const families,
`m = |X0|`.  All fields of Sub515 `paired_scales488` (with constancy
clauses appended), `Z438 ≥ 2^{-k}` via Sub457 `terminal_Z455` with the
ROW489/MOM489 tests transported along
`kernel455 (const X0) (const W0) (const γ0) i j = f0kernel489 X0 W0 γ0`
(defeq), and `Dom438` via Sub440 `dom438_arith` at the proved `Vol438`. -/
theorem sameCentre_dom489 {k N : ℕ} [NeZero N] (hk2 : 2 ≤ k) (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSne : S.Nonempty)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ alpha488 S)
    (hthr : oneThirteenthThreshold (C438Of 1000000) k ≤ (N : ℝ))
    {Γ : Finset (AddChar (ZMod N) ℂ)}
    (hΓcard : (Γ.card : ℝ) ≤ 8000 * Real.log (k : ℝ) + 24000)
    {x0 : ZMod N}
    (hdens0 : alpha488 S / 2 ≤ dens488 S (bohrSet Γ (rho488 k)) x0)
    (hRow : Row489 k (piece488 S (bohrSet Γ (rho488 k)) x0)
      (W0of (piece488 S (bohrSet Γ (rho488 k)) x0))
      (gamma0of (bohrSet Γ (rho488 k)) (piece488 S (bohrSet Γ (rho488 k)) x0)))
    (hMom : Mom489 k (piece488 S (bohrSet Γ (rho488 k)) x0)
      (W0of (piece488 S (bohrSet Γ (rho488 k)) x0))
      (gamma0of (bohrSet Γ (rho488 k)) (piece488 S (bohrSet Γ (rho488 k)) x0))
      (alpha488 S)) :
    ∃ (X' W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) (m : ℕ),
      0 < m ∧ (∀ i, m ≤ (X' i).card) ∧ (∀ j, 0 < γ j) ∧ (∀ j, γ j ≤ 1) ∧
      (∀ j, Real.exp (-(C442g * H442 k)) ≤ γ j) ∧
      (∀ j, (alpha488 S) ^ 2 / 2 ≤ γ j) ∧
      (∀ i, X' i ⊆ S) ∧ (∀ j, ∀ w ∈ W j, ∃ z ∈ S, w = z + z) ∧
      1 / (2 : ℝ) ^ k ≤ Z438 X' W γ ∧ Dom438 X' γ m ∧
      Vol438 1000000 (alpha488 S) k N m ∧
      (∀ j, alpha488 S / 2 ≤ γ j) ∧
      (N : ℝ) * alpha488 S * Real.exp (-(608000 * (H442 k) ^ 2)) / 2 ≤ (m : ℝ) ∧
      (∀ j, X' j = piece488 S (bohrSet Γ (rho488 k)) x0) ∧
      (∀ j, W j = W0of (piece488 S (bohrSet Γ (rho488 k)) x0)) ∧
      (∀ j, γ j = gamma0of (bohrSet Γ (rho488 k))
        (piece488 S (bohrSet Γ (rho488 k)) x0)) := by
  classical
  set B : Finset (ZMod N) := bohrSet Γ (rho488 k) with hBdef
  set α : ℝ := alpha488 S with hαdef
  set X0 : Finset (ZMod N) := piece488 S B x0 with hX0def
  set W0 : Finset (ZMod N) := W0of X0 with hW0def
  set γ0 : ℝ := gamma0of B X0 with hγ0def
  have hk1 : 1 ≤ k := by omega
  have hαpos : 0 < α := alpha488_pos hSne
  have hαle1 : α ≤ 1 := alpha488_le_one S
  have hρpos : 0 < rho488 k := rho488_pos (by omega)
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρpos.le⟩
  have hBcardpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hdens0' : α / 2 ≤ ((X0.card : ℝ)) / (B.card : ℝ) := hdens0
  have hX0card_ge : α * (B.card : ℝ) / 2 ≤ (X0.card : ℝ) := by
    have hmul := (le_div_iff₀ hBcardpos).mp hdens0'
    have e : α * (B.card : ℝ) / 2 = (α / 2) * (B.card : ℝ) := by ring
    rw [e]
    exact hmul
  have hmpos : 0 < X0.card := by
    have hposR : (0 : ℝ) < (X0.card : ℝ) :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < α * (B.card : ℝ) / 2) hX0card_ge
    exact_mod_cast hposR
  have hX0ne : X0.Nonempty := Finset.card_pos.mp hmpos
  have hWcard : W0.card = X0.card := W0of_card489 hNodd X0
  have hγ0eq : γ0 = ((X0.card : ℝ)) / (B.card : ℝ) := by
    rw [hγ0def]
    unfold gamma0of
    rw [W0of_card489 hNodd X0]
  have hγ_ge : α / 2 ≤ γ0 := by rw [hγ0eq]; exact hdens0'
  have hγpos : 0 < γ0 := lt_of_lt_of_le (half_pos hαpos) hγ_ge
  have hγle1 : γ0 ≤ 1 := by
    rw [hγ0eq]
    exact div_le_one_of_le₀ (by exact_mod_cast piece488_card_le) (Nat.cast_nonneg _)
  have hγsq : α ^ 2 / 2 ≤ γ0 := by
    have hα2le : α ^ 2 ≤ α := by
      have h := mul_le_mul_of_nonneg_left hαle1 hαpos.le
      rw [pow_two]
      simpa using h
    have h1 : α ^ 2 / 2 ≤ α / 2 := by linarith [hα2le]
    exact le_trans h1 hγ_ge
  have hγexp : Real.exp (-(C442g * H442 k)) ≤ γ0 := by
    have hlogαinv : Real.log α⁻¹ ≤ 4000 * H442 k :=
      log_alpha_inv_le442 hk2 hαlow
    rw [Real.log_inv] at hlogαinv
    have hexp4000 : Real.exp (-(4000 * H442 k)) ≤ α := by
      have h1 : -(4000 * H442 k) ≤ Real.log α := by linarith [hlogαinv]
      calc Real.exp (-(4000 * H442 k)) ≤ Real.exp (Real.log α) :=
            Real.exp_le_exp.mpr h1
        _ = α := Real.exp_log hαpos
    have h5000 : Real.exp (-(5000 * H442 k)) ≤ α / 2 := by
      have e : Real.exp (-(5000 * H442 k)) =
          Real.exp (-(4000 * H442 k)) * Real.exp (-(1000 * H442 k)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h1000 : Real.exp (-(1000 * H442 k)) ≤ 1 / 2 := by
        have hle : -(1000 * H442 k) ≤ -Real.log 2 := by
          have hH1 : (1 : ℝ) ≤ H442 k := H442_ge_one k
          linarith [log_two_le_one442, hH1]
        calc Real.exp (-(1000 * H442 k)) ≤ Real.exp (-Real.log 2) :=
              Real.exp_le_exp.mpr hle
          _ = 1 / 2 := by
              rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
              norm_num
      calc Real.exp (-(5000 * H442 k))
          = Real.exp (-(4000 * H442 k)) * Real.exp (-(1000 * H442 k)) := e
        _ ≤ α * (1 / 2) :=
            mul_le_mul hexp4000 h1000 (Real.exp_pos _).le hαpos.le
        _ = α / 2 := by ring
    have hC : C442g * H442 k = 5000 * H442 k := by unfold C442g; ring
    rw [hC]
    exact le_trans h5000 hγ_ge
  have hXS : X0 ⊆ S := piece488_subset
  have hWS : ∀ w ∈ W0, ∃ z ∈ S, w = z + z := by
    intro w hw
    rw [hW0def] at hw
    obtain ⟨z, hz, hzw⟩ := Finset.mem_image.mp hw
    exact ⟨z, hXS hz, hzw.symm⟩
  have hBcard_ge : ((rho488 k / 10) ^ Γ.card) * (N : ℝ) ≤ (B.card : ℝ) :=
    bohr488_card_ge hk1
  obtain ⟨hexpBnd, hexp608⟩ := exp_bound488 (N := N) hk1 hΓcard
  have hVol : Vol438 1000000 α k N X0.card := by
    unfold Vol438
    have hexp1 := hexpBnd
    unfold H442 at hexp1
    calc (N : ℝ) * α * Real.exp (-(1000000 * (k : ℝ) ^ 10 *
            (Real.log (2 * (k : ℝ)) + 1) ^ 7))
        ≤ (N : ℝ) * α * (((rho488 k / 10) ^ Γ.card) / 2) :=
          mul_le_mul_of_nonneg_left hexp1 (mul_nonneg (Nat.cast_nonneg _) hαpos.le)
      _ = α * (((rho488 k / 10) ^ Γ.card) * (N : ℝ)) / 2 := by ring
      _ ≤ α * (B.card : ℝ) / 2 := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBcard_ge hαpos.le) (by norm_num)
      _ ≤ (X0.card : ℝ) := hX0card_ge
  have hVol608 : (N : ℝ) * α * Real.exp (-(608000 * (H442 k) ^ 2)) / 2 ≤
      (X0.card : ℝ) := by
    have h2 : (N : ℝ) * Real.exp (-(608000 * (H442 k) ^ 2)) ≤ (B.card : ℝ) := by
      have hle1 : (N : ℝ) * Real.exp (-(608000 * (H442 k) ^ 2)) ≤
          (N : ℝ) * ((rho488 k / 10) ^ Γ.card) :=
        mul_le_mul_of_nonneg_left hexp608 (Nat.cast_nonneg _)
      have hle2 : (N : ℝ) * ((rho488 k / 10) ^ Γ.card) =
          ((rho488 k / 10) ^ Γ.card) * (N : ℝ) := by ring
      exact le_trans hle1 (hle2 ▸ hBcard_ge)
    have hle3 : α * ((N : ℝ) * Real.exp (-(608000 * (H442 k) ^ 2))) ≤
        α * (B.card : ℝ) :=
      mul_le_mul_of_nonneg_left h2 hαpos.le
    have e : (N : ℝ) * α * Real.exp (-(608000 * (H442 k) ^ 2)) / 2 =
        α * ((N : ℝ) * Real.exp (-(608000 * (H442 k) ^ 2))) / 2 := by ring
    rw [e]
    calc α * ((N : ℝ) * Real.exp (-(608000 * (H442 k) ^ 2))) / 2
        ≤ α * (B.card : ℝ) / 2 :=
          div_le_div_of_nonneg_right hle3 (by norm_num)
      _ ≤ (X0.card : ℝ) := hX0card_ge
  have hDom : Dom438 (fun _ : Fin k => X0) (fun _ : Fin k => γ0) X0.card :=
    dom438_arith 1000000 (by norm_num) hk2 hmpos (fun i => le_refl _) hVol
      hαlow hαle1 (fun j => hγsq) hthr
  obtain ⟨p, hp2, hpeven, hpL, hC2mom, hG2kmom⟩ := hMom
  have hBnd1 : (1 : ℝ) ≤ 2 / α := by
    rw [le_div_iff₀ hαpos]
    linarith [hαle1, hαpos]
  have hγB : (γ0)⁻¹ ≤ 2 / α := by
    have h := inv_anti₀ (half_pos hαpos) hγ_ge
    rwa [inv_div] at h
  have hFB : ∀ i j, i < j → ∀ (x_1 : ↥((fun _ : Fin k => X0) i))
      (y : ↥((fun _ : Fin k => X0) j)),
      0 ≤ kernel455 (fun _ : Fin k => X0) (fun _ : Fin k => W0)
          (fun _ : Fin k => γ0) i j x_1 y ∧
        kernel455 (fun _ : Fin k => X0) (fun _ : Fin k => W0)
          (fun _ : Fin k => γ0) i j x_1 y ≤ 2 / α :=
    kernel455_bounds455 (X' := fun _ : Fin k => X0) (W := fun _ : Fin k => W0)
      (N := N) hBnd1 (fun j => hγB) (fun j => hγpos)
  have hrow : ∀ i j, i < j → ∀ x : ↥((fun _ : Fin k => X0) i),
      1 - 1 / (9216 * (k : ℝ) ^ 2) ≤
        weightedExpect uniformWeight
          (kernel455 (fun _ : Fin k => X0) (fun _ : Fin k => W0)
            (fun _ : Fin k => γ0) i j x) := by
    intro i j _ x
    exact hRow x
  have hC2 : ∀ i j, i < j →
      uniformGridRawMoment 2 ((9216 * k ^ 2) * (p + 1))
        (kernel455 (fun _ : Fin k => X0) (fun _ : Fin k => W0)
          (fun _ : Fin k => γ0) i j) ≤ (2 : ℝ) ^ (p + 1) := by
    intro i j _
    exact hC2mom
  have hG2k : ∀ i j, i < j →
      uniformGridRawMoment (2 * k) (k * p)
        (kernel455 (fun _ : Fin k => X0) (fun _ : Fin k => W0)
          (fun _ : Fin k => γ0) i j) ≤ (2 : ℝ) ^ (k * p) := by
    intro i j _
    exact hG2kmom
  have hZ : 1 / (2 : ℝ) ^ k ≤ Z438 (fun _ : Fin k => X0) (fun _ : Fin k => W0)
      (fun _ : Fin k => γ0) :=
    terminal_Z455 (fun i => hX0ne) hBnd1 hp2 hpeven hpL hFB hrow hC2 hG2k
  refine ⟨fun _ : Fin k => X0, fun _ : Fin k => W0, fun _ : Fin k => γ0,
    X0.card, hmpos, fun i => le_refl _, fun j => hγpos, fun j => hγle1,
    fun j => hγexp, fun j => hγsq, fun i => hXS, fun j w hw => hWS w hw,
    hZ, hDom, hVol, fun j => hγ_ge, hVol608, fun j => rfl, fun j => rfl,
    fun j => rfl⟩

/-- Configuration from the same-centre scales: Sub440 `config438_of_count`
applied to `sameCentre_dom489`. -/
theorem config489_of_sameCentre {k N : ℕ} [NeZero N] (hk2 : 2 ≤ k) (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSne : S.Nonempty)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ alpha488 S)
    (hthr : oneThirteenthThreshold (C438Of 1000000) k ≤ (N : ℝ))
    {Γ : Finset (AddChar (ZMod N) ℂ)}
    (hΓcard : (Γ.card : ℝ) ≤ 8000 * Real.log (k : ℝ) + 24000)
    {x0 : ZMod N}
    (hdens0 : alpha488 S / 2 ≤ dens488 S (bohrSet Γ (rho488 k)) x0)
    (hRow : Row489 k (piece488 S (bohrSet Γ (rho488 k)) x0)
      (W0of (piece488 S (bohrSet Γ (rho488 k)) x0))
      (gamma0of (bohrSet Γ (rho488 k)) (piece488 S (bohrSet Γ (rho488 k)) x0)))
    (hMom : Mom489 k (piece488 S (bohrSet Γ (rho488 k)) x0)
      (W0of (piece488 S (bohrSet Γ (rho488 k)) x0))
      (gamma0of (bohrSet Γ (rho488 k)) (piece488 S (bohrSet Γ (rho488 k)) x0))
      (alpha488 S)) :
    ∃ a : Fin k → ZMod N, (∀ i, a i ∈ S) ∧ Function.Injective a ∧
      ∀ i j : Fin k, i < j → ∃ z ∈ S, a i + a j = z + z := by
  obtain ⟨X', W, γ, m, hmpos, hmle, hγpos, -, -, -, hXS, hWS, hZ, hDom, -,
    -, -, -, -, -⟩ :=
    sameCentre_dom489 hk2 hNodd hSne hαlow hthr hΓcard hdens0 hRow hMom
  exact config438_of_count hmpos hmle hγpos hXS hWS hZ hDom

/-- **Existence form:** the good shift `x0` is chosen unconditionally
(first moment); ROW489/MOM489 are required at every good shift. -/
theorem exists_sameCentre_dom489 {k N : ℕ} [NeZero N] (hk2 : 2 ≤ k) (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSne : S.Nonempty)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ alpha488 S)
    (hthr : oneThirteenthThreshold (C438Of 1000000) k ≤ (N : ℝ))
    {Γ : Finset (AddChar (ZMod N) ℂ)}
    (hΓcard : (Γ.card : ℝ) ≤ 8000 * Real.log (k : ℝ) + 24000)
    (hRowMom : ∀ x0 : ZMod N,
      alpha488 S / 2 ≤ dens488 S (bohrSet Γ (rho488 k)) x0 →
      Row489 k (piece488 S (bohrSet Γ (rho488 k)) x0)
        (W0of (piece488 S (bohrSet Γ (rho488 k)) x0))
        (gamma0of (bohrSet Γ (rho488 k)) (piece488 S (bohrSet Γ (rho488 k)) x0)) ∧
      Mom489 k (piece488 S (bohrSet Γ (rho488 k)) x0)
        (W0of (piece488 S (bohrSet Γ (rho488 k)) x0))
        (gamma0of (bohrSet Γ (rho488 k)) (piece488 S (bohrSet Γ (rho488 k)) x0))
        (alpha488 S)) :
    ∃ x0 : ZMod N, ∃ (X' W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) (m : ℕ),
      0 < m ∧ (∀ i, m ≤ (X' i).card) ∧ (∀ j, 0 < γ j) ∧ (∀ j, γ j ≤ 1) ∧
      (∀ j, Real.exp (-(C442g * H442 k)) ≤ γ j) ∧
      (∀ j, (alpha488 S) ^ 2 / 2 ≤ γ j) ∧
      (∀ i, X' i ⊆ S) ∧ (∀ j, ∀ w ∈ W j, ∃ z ∈ S, w = z + z) ∧
      1 / (2 : ℝ) ^ k ≤ Z438 X' W γ ∧ Dom438 X' γ m ∧
      Vol438 1000000 (alpha488 S) k N m ∧
      (∀ j, alpha488 S / 2 ≤ γ j) ∧
      (N : ℝ) * alpha488 S * Real.exp (-(608000 * (H442 k) ^ 2)) / 2 ≤ (m : ℝ) := by
  have hBne : (bohrSet Γ (rho488 k)).Nonempty :=
    ⟨0, zero_mem_bohrSet (rho488_pos (by omega)).le⟩
  obtain ⟨x0, hdens0, -⟩ := exists_good_shift489 hSne hBne
  obtain ⟨hRow, hMom⟩ := hRowMom x0 hdens0
  obtain ⟨X', W, γ, m, hmpos, hmle, hγpos, hγle1, hγexp, hγsq, hXS, hWS, hZ,
    hDom, hVol, hγge, hVol608, -, -, -⟩ :=
    sameCentre_dom489 hk2 hNodd hSne hαlow hthr hΓcard hdens0 hRow hMom
  exact ⟨x0, X', W, γ, m, hmpos, hmle, hγpos, hγle1, hγexp, hγsq, hXS, hWS,
    hZ, hDom, hVol, hγge, hVol608⟩

/-- **Same-centre Dom438 from Dens489:** ROW489 supplied by
`row489_of_dens489` (Dens489 at piece `P`, centres `C2`, with coverage
`∀x∈X0,∀y∈X0, x+y∈C2` — instantiate via `coverage489` at
`P = Bohr(Γ,ρ/2)`, `C2 = 2x0 + Bohr(Γ,2ρ)`), MOM489 as hypothesis. -/
theorem sameCentre_dom489_of_dens489 {k N : ℕ} [NeZero N] (hk2 : 2 ≤ k)
    (hNodd : Odd N)
    {S : Finset (ZMod N)} (hSne : S.Nonempty)
    (hαlow : 1 / (17 * (Sub69MdblBound.Dd k) ^ 4) ≤ alpha488 S)
    (hthr : oneThirteenthThreshold (C438Of 1000000) k ≤ (N : ℝ))
    {Γ : Finset (AddChar (ZMod N) ℂ)}
    (hΓcard : (Γ.card : ℝ) ≤ 8000 * Real.log (k : ℝ) + 24000)
    {x0 : ZMod N}
    (hdens0 : alpha488 S / 2 ≤ dens488 S (bohrSet Γ (rho488 k)) x0)
    {P C2 : Finset (ZMod N)} {ε : ℝ}
    (hDens : Dens489 (piece488 S (bohrSet Γ (rho488 k)) x0)
      (W0of (piece488 S (bohrSet Γ (rho488 k)) x0)) P C2
      (gamma0of (bohrSet Γ (rho488 k)) (piece488 S (bohrSet Γ (rho488 k)) x0)) ε)
    (hP : P.Nonempty) (hcov : ∀ x ∈ piece488 S (bohrSet Γ (rho488 k)) x0,
      ∀ y ∈ piece488 S (bohrSet Γ (rho488 k)) x0, x + y ∈ C2)
    (hε : 2 * ε ≤ 1 / (9216 * (k : ℝ) ^ 2))
    (hMom : Mom489 k (piece488 S (bohrSet Γ (rho488 k)) x0)
      (W0of (piece488 S (bohrSet Γ (rho488 k)) x0))
      (gamma0of (bohrSet Γ (rho488 k)) (piece488 S (bohrSet Γ (rho488 k)) x0))
      (alpha488 S)) :
    ∃ (X' W : Fin k → Finset (ZMod N)) (γ : Fin k → ℝ) (m : ℕ),
      0 < m ∧ (∀ i, m ≤ (X' i).card) ∧ (∀ j, 0 < γ j) ∧ (∀ j, γ j ≤ 1) ∧
      (∀ j, Real.exp (-(C442g * H442 k)) ≤ γ j) ∧
      (∀ j, (alpha488 S) ^ 2 / 2 ≤ γ j) ∧
      (∀ i, X' i ⊆ S) ∧ (∀ j, ∀ w ∈ W j, ∃ z ∈ S, w = z + z) ∧
      1 / (2 : ℝ) ^ k ≤ Z438 X' W γ ∧ Dom438 X' γ m ∧
      Vol438 1000000 (alpha488 S) k N m ∧
      (∀ j, alpha488 S / 2 ≤ γ j) ∧
      (N : ℝ) * alpha488 S * Real.exp (-(608000 * (H442 k) ^ 2)) / 2 ≤ (m : ℝ) ∧
      (∀ j, X' j = piece488 S (bohrSet Γ (rho488 k)) x0) ∧
      (∀ j, W j = W0of (piece488 S (bohrSet Γ (rho488 k)) x0)) ∧
      (∀ j, γ j = gamma0of (bohrSet Γ (rho488 k))
        (piece488 S (bohrSet Γ (rho488 k)) x0)) := by
  classical
  set B : Finset (ZMod N) := bohrSet Γ (rho488 k) with hBdef
  set X0 : Finset (ZMod N) := piece488 S B x0 with hX0def
  have hαpos : 0 < alpha488 S := alpha488_pos hSne
  have hρpos : 0 < rho488 k := rho488_pos (by omega)
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρpos.le⟩
  have hBcardpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hdens0' : alpha488 S / 2 ≤ ((X0.card : ℝ)) / (B.card : ℝ) := hdens0
  have hX0card_ge : alpha488 S * (B.card : ℝ) / 2 ≤ (X0.card : ℝ) := by
    have hmul := (le_div_iff₀ hBcardpos).mp hdens0'
    have e : alpha488 S * (B.card : ℝ) / 2 = (alpha488 S / 2) * (B.card : ℝ) := by ring
    rw [e]
    exact hmul
  have hmpos : 0 < X0.card := by
    have hposR : (0 : ℝ) < (X0.card : ℝ) :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < alpha488 S * (B.card : ℝ) / 2)
        hX0card_ge
    exact_mod_cast hposR
  have hγ0pos : 0 < gamma0of B X0 := by
    have hγ0eq : gamma0of B X0 = ((X0.card : ℝ)) / (B.card : ℝ) := by
      unfold gamma0of
      rw [W0of_card489 hNodd X0]
    rw [hγ0eq]
    exact div_pos (by exact_mod_cast hmpos) hBcardpos
  have hRow : Row489 k X0 (W0of X0) (gamma0of B X0) :=
    row489_of_dens489 hDens hP hcov (Finset.card_pos.mp hmpos) hγ0pos hε
  exact sameCentre_dom489 hk2 hNodd hSne hαlow hthr hΓcard hdens0 hRow hMom

#print axioms exists_good_shift489
#print axioms weightedExpect_f0kernel489
#print axioms avg_rowCount489
#print axioms row489_of_dens489
#print axioms coverage489
#print axioms sameCentre_dom489
#print axioms config489_of_sameCentre
#print axioms exists_sameCentre_dom489
#print axioms sameCentre_dom489_of_dens489

end
end Erdos787Analytic.Sub519Dom2
