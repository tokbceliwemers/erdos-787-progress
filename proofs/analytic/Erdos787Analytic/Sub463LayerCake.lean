import Erdos787Analytic.Sub446Cor
import Erdos787Analytic.Sub456OutSpan
import Erdos787Analytic.Sub453Coset
import Erdos787Analytic.Sub438Trim

/-!
# Sub460 — layer-cake carrier, its (correct) Fourier bounds, and τE extraction

Scratch only: `C:\Temp\opencode\sub460_layercake.lean`.
Namespace `Erdos787Analytic.Sub463LayerCake`.
Verify from `C:\Users\skaya\Desktop\temp\proofs\analytic`:
`lake env lean C:\Temp\opencode\sub460_layercake.lean`. No `lake build`.

## Verbatim normalisations (read in tree)

* `relCoeff264 A χ = fourierCoeff (densityOfSubset A) χ`
  (`Sub296SandersRel.lean:83`), i.e. for nonempty `A`,
  `relCoeff264 A χ = (A.card:ℂ)⁻¹ * ∑ x∈A, conj (χ x)`
  (`Sub446Cor.relCoeff264_apply442`), `‖relCoeff264 A χ‖ ≤ 1`,
  `∑χ ‖relCoeff264 A χ‖² = card G / card A`
  (`Sub446Cor.sum_relCoeff_sq442`).
* `discNorm442 B W X' T = (∑x∈T,∑y∈X', if x+y∈W then
  ((W.card:ℝ)/(B.card:ℝ))⁻¹ else 0)/((T.card:ℝ)*(X'.card:ℝ))`
  (`Sub446Cor.lean:334-337`), and `discNorm442_eq442` (`:397-404`):
  `((discNorm442:ℝ):ℂ) = ((B.card:ℂ)/(card G:ℂ)) *
   ∑χ, rel_Wχ * conj(rel_Tχ) * conj(rel_{X'}χ)`; the `χ=0` term is
  `|B|/card G`, **not** `1`.
* Trim (`Sub438Trim.trim438_spec438`, `:320-331`): bad carrier `T i`,
  `|T i| ≥ (1/(10000·d·k))|X i|`, double average `≤1-1/d`, every carrier
  row `rowMean438 F Xp i j x < 1-1/d`.  For
  `F_ij(x,y) = if x+y∈W then (|W|/|B|)⁻¹ else 0` the row mean is
  exactly `rowMean460 B W X' x` below (same sum/card), with `eps=1/d`.
  `discNorm448_of_trim448` (Sub449 `Sub449OutSpan.lean:141-145`) is
  definitional: that double average **is** `discNorm442 B W X' T ≤ 1-eps`
  in *unscaled* units.
* Scaled units (Sub456 `scaledDisc455`, `:152-153`):
  `D̃ = (|G|/|B|)·discNorm442`, and `scaledDisc455_sub_one_eq455`
  (`:159-163`): `((D̃-1:ℝ):ℂ) = inSum448 + outSum448`, where
  `inSum448/outSum448` are the `spanΓ∖{0}` / `χ∉spanΓ` parts of
  `∑χ conj(rel_Tχ·rel_{X'}χ)·rel_Wχ` (Sub449 `:109-117`).
* `inSum_norm_le455` (Sub456 `:334-339`): modulo `SamplerDefect455`
  (`:300-326`), `‖inSum448‖ ≤ (2·((2:ℝ)^s)⁻¹)·(|G|/√(|T||X'|))`.
  Conjunct (b) of `SamplerDefect455` is the plain `H`-translate `L¹`
  defect for `1_T,1_{X'},1_W` by `h∈coordKerSubgroup γ` at level
  `2^{-s}`; conjuncts (c)+(d) are what `inSum_norm_le455` uses
  (via Sub453 `inSum_decomp452` `rel_W=(rel_W-rel_B)+rel_B` and
  `inSum_coset_dev452`, `Sub453Coset.lean:773-798`).

## What is proved here

1. **Layer-cake pointwise (§1).** For `eps>0`, `g:G→ℝ`,
   `indReal460 T x ≤ (1-g x)_+/eps` whenever rows of `T` satisfy
   `g x ≤ 1-eps` (`layercake460`; `indReal460 T = Set.indicator ↑T 1`,
   this Mathlib having no plain-function `Finset.indicator`), and for
   the complex `ind442` form.  Specialised to
   `T = badSet460 B W X' eps` (§2), whose rows are
   `rowMean460 B W X' x ≤ 1-eps` (trim438 carrier shape).
2. **Correct convolution identity (§2).**
   `fourierCoeff_rowMean460`: for
   `g(x) = E_{y∈X'} 1_W(x+y)/γ_W`, `γ_W=|W|/|B|`,
   `ĝ(χ) = (|B|/|G|)·rel_W(χ)·conj(rel_{X'}(χ))`.
   Also `∑_{x∈G} g(x) = |B|`, i.e. `E_G g = |B|/|G| = α_B` — **not**
   `1` (average over the carrier ambient `B` is not `1` either;
   e.g. `G=ZMod 4`, `B={0,1}`, `W={0}`, `X'={1}` gives `g≡0` on `B`).
   Hence `∑_G |1-g| ≤ |G|+|B| ≤ 2|G|`.
3. **Fourier bounds (§3).** The valid general bound from layer-cake is
   the `L¹` bound `‖rel_T χ‖ ≤ (∑_x (1-g x)_+)/(eps·|T|) ≤
   (|G|+|B|)/(eps·|T|)` for all `χ` (no `χ` dependence; useless alone
   when `|T|/|G|` is tiny, as flagged in the assignment sketch).
   The decomposition `(1-g)_+ = (1-g) + (g-1)_+` gives a bound for
   the Fourier coefficient of `(1-g)_+` itself
   (`norm_fourierCoeff_posPart460_le`), hence, with §2,
   `‖(1-g)_+^ (χ)‖ ≤ α_B·(‖rel_Wχ‖‖rel_{X'}χ‖+1)` for `χ≠0`.
   **This does not transfer to `rel_T`:** pointwise domination by a
   nonnegative function does not dominate a Fourier coefficient
   (phases cancel).  §6 formalises a `ZMod 2` counterexample
   (`not_sharp_transfer460`): `g=(1/2,3/4)`, `eps=1/2`, `T={0}`,
   layer-cake holds, `‖rel_T χ‖=1`, but
   `(|G|/|T|)·‖((1-g)_+/eps)^ χ‖ = 1/2 < 1`, and even
   `(|G|/(eps|T|))·(|ĝχ| + E_G(g-1)_+) = 1/2 < 1`.
   So the "sharp form via `ghat`" step as sketched is false for
   general `g≥0`; the `(g-1)_+` error term does not repair it.
   Sub215 `pairRel215_fourier` is also **not** this convolution: it is
   the `ZMod N` (odd `N`) pair count `a+b∈2S` with coefficient at
   `ψ+ψ` for `ind(2S)` (`Sub215FourierPair.lean:175-179`).  Our `g`
   has `1_W(x+y)`, coefficient at `χ` itself, factor `α_B`.
   Moreover doubling-out-of-span is false in general duals:
   `double_mem_span460` (`ZMod 2`, `γ≡0`, `χ` nontrivial:
   `χ∉spanΓ` but `χ+χ=0∈spanΓ`); it needs `2` invertible on the dual.
4. **τE extraction (§4), conditional and with exact constants.**
   Modulo (i) **scaled** deviation `epss ≤ |D̃-1|` (not trim alone:
   `D≤1-eps` unscaled gives only `D̃≤(|G|/|B|)(1-eps)`,
   §5 `scaledDev460_of_trim460` records the extra hypothesis needed,
   equivalent to `epss ≤ 1-(1-eps)/α_B`) and (ii) `InSum460`
   (`‖inSum448‖≤epss/2`, verbatim `inSum_norm_le455` RHS at level
   `s`), there is an active `χ∉spanΓ` and
   `τE=min‖rel_Wχ‖(1/4)` with
   `min(epss²·α_X'·δB·α_B²/4, 1/16) ≤ τE²`, `α_B=|B|/|G|`,
   `α_X'≤|X'|/|B|`, `δB≤|T|/|B|`.  Constant `c460=1/4`.
   Unscaled form (`tauE460_unscaled`): from
   `εu ≤ |D-α_B|` and `‖inSum‖≤(|G|/|B|)(εu/2)` one gets
   `min(εu²·α_X'·δB/4, 1/16) ≤ τE²` — the Sub446
   `cor442_proved`/`exists_large_relCoeff_of_deviation442` shape
   (factor `1/4` from halving the deviation between in/out).
   The stronger claimed forms
   `τE² ≥ c·eps²·α_X'·α_B` (no `δB`, one power of `α_B`) and
   `τE² ≥ c·eps²·δB·α_X'·(|G|/|B|)²` do **not** follow from the
   inputs above: the scalings in the tree normalisations give
   `δB·α_B²` (scaled) resp. `δB` (unscaled), and §3 shows the
   layer-cake/`ghat` route that was to remove `δB` is invalid as
   stated.  Any `δB`-free bound needs extra structure not in tree.

## Gaps (isolated, not hidden)

* Scaled deviation `epss≤|D̃-1|` from trim: false from
  `discNorm442≤1-eps` alone (Sub449 gap 1; `D=α_B` has deviation 0).
  §5 states the correct sufficient extra condition.
* `InSum460` needs `SamplerDefect455` (c)+(d); (b) plain
  `H`-translates do not imply (d) (Sub456 §5 obstruction).
* Sharp layer-cake→Fourier transfer for `rel_T`: false in general
  (§6).  The `L¹` bound of §3 is the valid form.
-/

open Erdos787Analytic
open Erdos787Analytic.Sub127L2kEnergy
open Erdos787Analytic.Sub296SandersRel
open Erdos787Analytic.Sub314Iiiv
open Erdos787Analytic.Sub438Trim
open Erdos787Analytic.Sub446Cor
open Erdos787Analytic.Sub449OutSpan
open Erdos787Analytic.Sub453Coset
open Erdos787Analytic.Sub456OutSpan
open Erdos787Analytic.Sub311SsP
open Erdos787Analytic.Sub317Sampling

namespace Erdos787Analytic.Sub463LayerCake

set_option maxHeartbeats 1200000

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## §1. Layer-cake pointwise -/

/-- Positive part `(t)_+ = max t 0`. -/
noncomputable def posPart460 (t : ℝ) : ℝ := max t 0

theorem posPart460_nonneg (t : ℝ) : 0 ≤ posPart460 t :=
  le_max_right _ _

theorem le_posPart460 (t : ℝ) : t ≤ posPart460 t :=
  le_max_left _ _

theorem posPart460_le_abs (t : ℝ) : posPart460 t ≤ |t| :=
  max_le (le_abs_self t) (abs_nonneg t)

/-- `(1-a)_+ = (1-a) + (a-1)_+` (exact real decomposition). -/
theorem posPart460_sub_eq (a : ℝ) :
    posPart460 (1 - a) = (1 - a) + posPart460 (a - 1) := by
  unfold posPart460
  by_cases h : a ≤ 1
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ 1 - a),
      max_eq_right (by linarith : a - 1 ≤ 0)]
    ring
  · push_neg at h
    rw [max_eq_right (by linarith : 1 - a ≤ 0),
      max_eq_left (by linarith : (0 : ℝ) ≤ a - 1)]
    ring

/-- Real indicator of a finset, `(T.indicator 1) x` form.  (This
Mathlib has no `Finset.indicator` for plain functions; `indReal460`
is definitionally `Set.indicator (↑T : Set G) 1`, see next lemma.) -/
noncomputable def indReal460 (T : Finset G) : G → ℝ :=
  fun x => if x ∈ T then 1 else 0

theorem indReal460_apply (T : Finset G) (x : G) :
    indReal460 T x = if x ∈ T then 1 else 0 := rfl

theorem indReal460_of_mem {T : Finset G} {x : G} (hx : x ∈ T) :
    indReal460 T x = 1 := if_pos hx

theorem indReal460_of_notMem {T : Finset G} {x : G} (hx : x ∉ T) :
    indReal460 T x = 0 := if_neg hx

theorem indReal460_eq_set_indicator (T : Finset G) (x : G) :
    indReal460 T x = Set.indicator (↑T : Set G) 1 x := by
  by_cases hx : x ∈ T <;>
    simp [indReal460_apply, Set.indicator_apply, hx]

/-- **Layer-cake pointwise (indicator form):**
`indReal460 T x ≤ (1-g x)_+/eps` whenever every row of `T` has
`g x ≤ 1-eps`.  On `T`, `(1-g x)/eps ≥ 1`; off `T` the indicator is
`0 ≤ (1-g x)_+/eps`.  No sign assumption on `g` is needed. -/
theorem layercake460 {g : G → ℝ} {T : Finset G} {eps : ℝ} (heps : 0 < eps)
    (hT : ∀ x ∈ T, g x ≤ 1 - eps) (x : G) :
    indReal460 T x ≤ posPart460 (1 - g x) / eps := by
  by_cases hx : x ∈ T
  · rw [indReal460_of_mem hx]
    rw [le_div_iff₀ heps]
    have h1 : eps ≤ 1 - g x := by linarith [hT x hx]
    calc (1 : ℝ) * eps = eps := one_mul _
      _ ≤ 1 - g x := h1
      _ ≤ posPart460 (1 - g x) := le_posPart460 _
  · rw [indReal460_of_notMem hx]
    exact div_nonneg (posPart460_nonneg _) heps.le

/-- Complex `ind442` form of layer-cake:
`‖ind442 T x‖ ≤ (1-g x)_+/eps` under the same row hypothesis. -/
theorem norm_ind442_le460 {g : G → ℝ} {T : Finset G} {eps : ℝ}
    (heps : 0 < eps) (hT : ∀ x ∈ T, g x ≤ 1 - eps) (x : G) :
    ‖ind442 T x‖ ≤ posPart460 (1 - g x) / eps := by
  have h := layercake460 heps hT x
  by_cases hx : x ∈ T
  · have h1 : ind442 T x = 1 := by simp [ind442, hx]
    rw [h1, norm_one]
    rwa [indReal460_apply, if_pos hx] at h
    -- the `simp only [Pi.one_apply]` normal form is defeq to `1`
  · have h0 : ind442 T x = 0 := by simp [ind442, hx]
    rw [h0, norm_zero]
    exact div_nonneg (posPart460_nonneg _) heps.le

/-! ## §2. Row mean `g`, carrier, and the convolution identity -/

/-- Row mean `g_BWX'(x) = E_{y∈X'} F(x,y)` for
`F(x,y) = if x+y∈W then (|W|/|B|)⁻¹ else 0` (the `trim438` kernel at
`γ_W = |W|/|B|`). -/
noncomputable def rowMean460 (B W X' : Finset G) (x : G) : ℝ :=
  (∑ y ∈ X', if x + y ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0) /
    ((X'.card : ℝ))

/-- Carrier `T = {x∈B | g(x) ≤ 1-eps}` (`bad438` shape, `≤` form). -/
noncomputable def badSet460 (B W X' : Finset G) (eps : ℝ) : Finset G :=
  B.filter (fun x => rowMean460 B W X' x ≤ 1 - eps)

theorem mem_badSet460 {B W X' : Finset G} {eps : ℝ} {x : G} :
    x ∈ badSet460 B W X' eps ↔
      x ∈ B ∧ rowMean460 B W X' x ≤ 1 - eps := by
  simp [badSet460]

/-- Layer-cake for the trim carrier `badSet460`. -/
theorem layercake_badSet460 {B W X' : Finset G} {eps : ℝ}
    (heps : 0 < eps) (x : G) :
    indReal460 (badSet460 B W X' eps) x ≤
      posPart460 (1 - rowMean460 B W X' x) / eps :=
  layercake460 heps (fun x hx => (mem_badSet460.mp hx).2) x

theorem rowMean460_nonneg {B W X' : Finset G} (x : G) :
    0 ≤ rowMean460 B W X' x := by
  unfold rowMean460
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  refine Finset.sum_nonneg fun y _ => ?_
  split_ifs with h
  · exact inv_nonneg.mpr
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · exact le_refl 0

/-- `(|W|/|B|)⁻¹·|W| = |B|` (real scalar in `F`). -/
theorem card_mul_inv460 {B W : Finset G} (hB : B.Nonempty)
    (hW : W.Nonempty) :
    (W.card : ℝ) * ((W.card : ℝ) / (B.card : ℝ))⁻¹ = (B.card : ℝ) := by
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hB
  have hWpos : (0 : ℝ) < (W.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hW
  field_simp

/-- Inner sum over the whole group: for fixed `y`,
`∑_{x∈G} (if x+y∈W then c else 0) = |W|·c` (reindexing `z=x+y`). -/
theorem sum_ite_add460 {W : Finset G} {c : ℝ} (y : G) :
    (∑ x : G, if x + y ∈ W then c else 0) = (W.card : ℝ) * c := by
  have himg : (Finset.univ.image (fun x : G => x + y)) = Finset.univ := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨z - y, sub_add_cancel z y⟩
  calc (∑ x : G, if x + y ∈ W then c else 0)
      = ∑ z ∈ Finset.univ.image (fun x : G => x + y),
          (if z ∈ W then c else 0) := by
        rw [Finset.sum_image (s := Finset.univ)
          (fun a _ b _ hab => injective_add_right452 y hab)]
    _ = ∑ z : G, (if z ∈ W then c else 0) := by rw [himg]
    _ = ∑ z ∈ W, c := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = (W.card : ℝ) * c := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **`∑_{x∈G} g(x) = |B|`**, i.e. `E_G g = |B|/|G| = α_B` (not `1`). -/
theorem sum_rowMean460 {B W X' : Finset G} (hB : B.Nonempty)
    (hW : W.Nonempty) (hX' : X'.Nonempty) :
    (∑ x : G, rowMean460 B W X' x) = (B.card : ℝ) := by
  have hX'pos : (0 : ℝ) < (X'.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hX'
  have hswap : (∑ x : G, ∑ y ∈ X',
        if x + y ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0) =
      ∑ y ∈ X', ∑ x : G,
        if x + y ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0 :=
    Finset.sum_comm
  calc (∑ x : G, rowMean460 B W X' x)
      = (∑ x : G, ∑ y ∈ X',
          if x + y ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0) /
          ((X'.card : ℝ)) := by
        unfold rowMean460
        rw [Finset.sum_div]
    _ = (∑ y ∈ X', ∑ x : G,
          if x + y ∈ W then ((W.card : ℝ) / (B.card : ℝ))⁻¹ else 0) /
          ((X'.card : ℝ)) := by rw [hswap]
    _ = ((X'.card : ℝ) * ((W.card : ℝ) *
          ((W.card : ℝ) / (B.card : ℝ))⁻¹)) / ((X'.card : ℝ)) := by
        congr 1
        rw [Finset.sum_congr rfl (g := fun _ => (W.card : ℝ) *
          ((W.card : ℝ) / (B.card : ℝ))⁻¹)
          (fun y _ => sum_ite_add460 y),
          Finset.sum_const, nsmul_eq_mul]
    _ = (B.card : ℝ) := by
        rw [card_mul_inv460 hB hW]
        field_simp [hX'pos.ne']

/-- `∑_{x∈G} |1-g(x)| ≤ |G|+|B|` for the convolution row mean
(`|1-g| ≤ 1+g` since `g≥0`). -/
theorem sum_abs_one_sub_rowMean460_le {B W X' : Finset G}
    (hB : B.Nonempty) (hW : W.Nonempty) (hX' : X'.Nonempty) :
    (∑ x : G, |1 - rowMean460 B W X' x|) ≤
      (Fintype.card G : ℝ) + (B.card : ℝ) := by
  calc (∑ x : G, |1 - rowMean460 B W X' x|)
      ≤ ∑ x : G, (1 + rowMean460 B W X' x) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hg := rowMean460_nonneg (B := B) (W := W) (X' := X') x
        calc |1 - rowMean460 B W X' x|
            ≤ |1| + |rowMean460 B W X' x| := abs_sub _ _
          _ = 1 + rowMean460 B W X' x := by
              rw [abs_one, abs_of_nonneg hg]
    _ = (Fintype.card G : ℝ) + (B.card : ℝ) := by
        rw [Finset.sum_add_distrib, sum_rowMean460 hB hW hX']
        simp

theorem conj_char_sub460 (χ : AddChar G ℂ) (z y : G) :
    (starRingEnd ℂ) (χ (z - y)) = (starRingEnd ℂ) (χ z) * χ y := by
  rw [AddChar.map_sub_eq_div, map_div₀, ← AddChar.inv_apply_eq_conj χ y,
    div_inv_eq_mul]

/-- Complex row-mean function (cast of `rowMean460`). -/
noncomputable def rowMeanFun460 (B W X' : Finset G) : G → ℂ :=
  fun x => ((rowMean460 B W X' x : ℝ) : ℂ)

/-- **Convolution identity (correct normalisation):**
`ĝ(χ) = (|B|/|G|)·rel_W(χ)·conj(rel_{X'}(χ))` for
`g(x)=E_{y∈X'}1_W(x+y)/γ_W`, `γ_W=|W|/|B|`.  No doubling of `χ`:
`1_W(x+y)` is a plain convolution.  (Sub215 `pairRel215_fourier`
concerns `ind(2S)` on odd `ZMod N`, coefficient at `ψ+ψ`.) -/
theorem fourierCoeff_rowMean460 {B W X' : Finset G}
    (hB : B.Nonempty) (hW : W.Nonempty) (hX' : X'.Nonempty)
    (χ : AddChar G ℂ) :
    fourierCoeff (rowMeanFun460 B W X') χ =
      (((B.card : ℂ) / (Fintype.card G : ℂ))) *
        relCoeff264 W χ * (starRingEnd ℂ) (relCoeff264 X' χ) := by
  classical
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hB
  have hWpos : (0 : ℝ) < (W.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hW
  have hX'pos : (0 : ℝ) < (X'.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hX'
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hBc : ((B.card : ℂ)) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr hB).ne'
  have hWc : ((W.card : ℂ)) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr hW).ne'
  have hX'c : ((X'.card : ℂ)) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr hX').ne'
  have hNc : ((Fintype.card G : ℂ)) ≠ 0 :=
    by exact_mod_cast Fintype.card_ne_zero
  set cR : ℝ := ((W.card : ℝ) / (B.card : ℝ))⁻¹ with hcRdef
  set cC : ℂ := (cR : ℂ) with hcCdef
  have hcW : (W.card : ℝ) * cR = (B.card : ℝ) := card_mul_inv460 hB hW
  have himg : ∀ y : G,
      (Finset.univ.image (fun x : G => x + y)) = Finset.univ := by
    intro y
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨z - y, sub_add_cancel z y⟩
  -- Inner reindexed sum at fixed `y`.
  have hinner : ∀ y : G,
      (∑ x : G, (if x + y ∈ W then cC else 0) * (starRingEnd ℂ) (χ x)) =
        cC * (∑ z ∈ W, (starRingEnd ℂ) (χ z)) * χ y := by
    intro y
    calc (∑ x : G, (if x + y ∈ W then cC else 0) * (starRingEnd ℂ) (χ x))
        = ∑ z ∈ Finset.univ.image (fun x : G => x + y),
            (if z ∈ W then cC else 0) * (starRingEnd ℂ) (χ (z - y)) := by
          rw [Finset.sum_image (s := Finset.univ)
            (fun a _ b _ hab => injective_add_right452 y hab)]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [add_sub_cancel_right]
      _ = ∑ z : G, (if z ∈ W then cC else 0) * (starRingEnd ℂ) (χ (z - y)) := by
          rw [himg y]
      _ = ∑ z ∈ W, cC * ((starRingEnd ℂ) (χ z) * χ y) := by
          have hterm : ∀ z : G,
              (if z ∈ W then cC else 0) * (starRingEnd ℂ) (χ (z - y)) =
                if z ∈ W then cC * ((starRingEnd ℂ) (χ z) * χ y) else 0 := by
            intro z
            by_cases hz : z ∈ W <;> simp [hz, conj_char_sub460]
          rw [Finset.sum_congr rfl (fun z _ => hterm z),
            Finset.sum_ite_mem, Finset.univ_inter]
      _ = cC * (∑ z ∈ W, (starRingEnd ℂ) (χ z)) * χ y := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ => ?_
          ring
  -- Expand `g` as a complex sum and swap.
  have hsum : (∑ x : G, rowMeanFun460 B W X' x * (starRingEnd ℂ) (χ x)) =
      (((X'.card : ℂ))⁻¹) *
        (cC * (∑ z ∈ W, (starRingEnd ℂ) (χ z)) *
          (∑ y ∈ X', χ y)) := by
    have hcast : ∀ x : G, rowMeanFun460 B W X' x * (starRingEnd ℂ) (χ x) =
        (((X'.card : ℂ))⁻¹) *
          ∑ y ∈ X', (if x + y ∈ W then cC else 0) *
            (starRingEnd ℂ) (χ x) := by
      intro x
      unfold rowMeanFun460 rowMean460
      push_cast [hcRdef, hcCdef]
      rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
      simp only [div_eq_inv_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : x + y ∈ W <;> simp [hy, hcCdef, hcRdef] <;> ring
    calc (∑ x : G, rowMeanFun460 B W X' x * (starRingEnd ℂ) (χ x))
        = ∑ x : G, (((X'.card : ℂ))⁻¹) *
            ∑ y ∈ X', (if x + y ∈ W then cC else 0) *
              (starRingEnd ℂ) (χ x) :=
          Finset.sum_congr rfl fun x _ => hcast x
      _ = (((X'.card : ℂ))⁻¹) *
            ∑ y ∈ X', ∑ x : G, (if x + y ∈ W then cC else 0) *
              (starRingEnd ℂ) (χ x) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (((X'.card : ℂ))⁻¹) *
            ∑ y ∈ X', cC * (∑ z ∈ W, (starRingEnd ℂ) (χ z)) * χ y := by
          congr 1
          exact Finset.sum_congr rfl fun y _ => hinner y
      _ = (((X'.card : ℂ))⁻¹) *
            (cC * (∑ z ∈ W, (starRingEnd ℂ) (χ z)) *
              (∑ y ∈ X', χ y)) := by
          rw [← Finset.mul_sum]
  -- Assemble with `relCoeff264` sums.
  have hcWc : ((W.card : ℂ)) * cC = ((B.card : ℂ)) := by
    have h : (((W.card : ℝ) * cR : ℝ) : ℂ) = ((B.card : ℝ) : ℂ) := by
      rw [hcW]
    push_cast [hcCdef] at h
    exact h
  have hSW : (∑ z ∈ W, (starRingEnd ℂ) (χ z)) =
      ((W.card : ℂ)) * relCoeff264 W χ := by
    rw [relCoeff264_apply442 hW]
    field_simp [hWc]
  have hSX : (∑ y ∈ X', χ y) =
      ((X'.card : ℂ)) * (starRingEnd ℂ) (relCoeff264 X' χ) :=
    sum_char_eq442 hX' χ
  unfold fourierCoeff
  rw [hsum, hSW, hSX]
  have hkey : ((Fintype.card G : ℂ))⁻¹ *
        (((X'.card : ℂ))⁻¹ *
          (cC * (((W.card : ℂ)) * relCoeff264 W χ) *
            (((X'.card : ℂ)) * (starRingEnd ℂ) (relCoeff264 X' χ)))) =
      ((((W.card : ℂ)) * cC) / (Fintype.card G : ℂ)) *
        relCoeff264 W χ * (starRingEnd ℂ) (relCoeff264 X' χ) := by
    field_simp [hX'c, hNc]
  rw [hkey, hcWc]

/-! ## §3. Fourier bounds: valid `L¹` bound, and the `(1-g)_+` decomposition -/

/-- **Valid Fourier bound from layer-cake (`L¹` form):**
`‖rel_T χ‖ ≤ (∑_x (1-g x)_+)/(eps·|T|)` for every `χ`.
Proof: triangle inequality on `∑_{x∈T} conj(χx)`, then
`|T| = ∑_{x∈T} 1 ≤ ∑_{x∈T}(1-g)_+/eps ≤ ∑_{x∈G}(1-g)_+/eps`. -/
theorem norm_relCoeff_le_L1_460 {T : Finset G} (hT : T.Nonempty)
    {g : G → ℝ} {eps : ℝ} (heps : 0 < eps)
    (hlayer : ∀ x : G, indReal460 T x ≤ posPart460 (1 - g x) / eps)
    (χ : AddChar G ℂ) :
    ‖relCoeff264 T χ‖ ≤ (∑ x : G, posPart460 (1 - g x)) / (eps * (T.card : ℝ)) := by
  have hTpos : (0 : ℝ) < (T.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hT
  have hsumT : (∑ x ∈ T, (1 : ℝ)) ≤
      ∑ x : G, posPart460 (1 - g x) / eps := by
    calc (∑ x ∈ T, (1 : ℝ))
        ≤ ∑ x ∈ T, posPart460 (1 - g x) / eps := by
          refine Finset.sum_le_sum fun x hx => ?_
          have h := hlayer x
          rwa [indReal460_apply, if_pos hx] at h
      _ ≤ ∑ x : G, posPart460 (1 - g x) / eps :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
            (fun x _ _ => div_nonneg (posPart460_nonneg _) heps.le)
  have hnorm : ‖∑ x ∈ T, (starRingEnd ℂ) (χ x)‖ ≤
      ∑ x : G, posPart460 (1 - g x) / eps := by
    calc ‖∑ x ∈ T, (starRingEnd ℂ) (χ x)‖
        ≤ ∑ x ∈ T, ‖(starRingEnd ℂ) (χ x)‖ := norm_sum_le _ _
      _ = ∑ x ∈ T, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [AddChar.norm_apply]
      _ ≤ ∑ x : G, posPart460 (1 - g x) / eps := hsumT
  calc ‖relCoeff264 T χ‖
      = ((T.card : ℝ))⁻¹ * ‖∑ x ∈ T, (starRingEnd ℂ) (χ x)‖ := by
        rw [relCoeff264_apply442 hT, norm_mul]
        simp
    _ ≤ ((T.card : ℝ))⁻¹ * (∑ x : G, posPart460 (1 - g x) / eps) :=
        mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hTpos.le)
    _ = (∑ x : G, posPart460 (1 - g x)) / (eps * (T.card : ℝ)) := by
        rw [← Finset.sum_div, div_eq_inv_mul, div_eq_inv_mul, mul_inv]
        ring

/-- Corollary for the convolution row mean:
`‖rel_T χ‖ ≤ (|G|+|B|)/(eps·|T|) ≤ 2|G|/(eps·|T|)` when `T` satisfies
the layer-cake row condition against `g=rowMean460 B W X'`.
In `δB=|T|/|B|`, `α_B=|B|/|G|` units this is
`≤ (1+α_B)/(eps·δB·α_B) ≤ 2/(eps·δB·α_B)` — the `L¹` bound, useless
alone for small `δB·α_B`. -/
theorem norm_relCoeff_badSet460_le {B W X' : Finset G} {eps : ℝ}
    (hB : B.Nonempty) (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : (badSet460 B W X' eps).Nonempty) (heps : 0 < eps)
    (χ : AddChar G ℂ) :
    ‖relCoeff264 (badSet460 B W X' eps) χ‖ ≤
      ((Fintype.card G : ℝ) + (B.card : ℝ)) /
        (eps * ((badSet460 B W X' eps).card : ℝ)) := by
  have h1 := norm_relCoeff_le_L1_460 hT heps
    (g := rowMean460 B W X') (layercake_badSet460 heps) χ
  refine le_trans h1 ?_
  have hTpos : (0 : ℝ) < ((badSet460 B W X' eps).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hT
  have hden : (0 : ℝ) < eps * ((badSet460 B W X' eps).card : ℝ) :=
    mul_pos heps hTpos
  have hsumle : (∑ x : G, posPart460 (1 - rowMean460 B W X' x)) ≤
      (Fintype.card G : ℝ) + (B.card : ℝ) :=
    le_trans (Finset.sum_le_sum fun x _ => posPart460_le_abs _)
      (sum_abs_one_sub_rowMean460_le hB hW hX')
  exact div_le_div_of_nonneg_right hsumle hden.le

theorem fourierCoeff_add460 (f h : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff (f + h) χ = fourierCoeff f χ + fourierCoeff h χ := by
  unfold fourierCoeff
  rw [← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.add_apply, add_mul]

theorem fourierCoeff_sub460 (f h : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff (f - h) χ = fourierCoeff f χ - fourierCoeff h χ := by
  unfold fourierCoeff
  rw [← mul_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.sub_apply, sub_mul]

theorem fourierCoeff_one460 (χ : AddChar G ℂ) :
    fourierCoeff (fun _ : G => (1 : ℂ)) χ = if χ = 0 then 1 else 0 := by
  have hNc : ((Fintype.card G : ℂ)) ≠ 0 :=
    by exact_mod_cast Fintype.card_ne_zero
  unfold fourierCoeff
  by_cases hχ : χ = 0
  · subst hχ
    simp [hNc]
  · rw [if_neg hχ]
    have hsum0 : (∑ x : G, χ x) = 0 :=
      AddChar.sum_eq_zero_iff_ne_zero.mpr hχ
    have hsumc : (∑ x : G, (starRingEnd ℂ) (χ x)) = 0 := by
      have h := congrArg (starRingEnd ℂ) hsum0
      simpa [map_sum] using h
    simp [hsumc]

/-- `‖fourierCoeff (cast∘h) χ‖ ≤ (∑|h|)/|G|` (triangle, `L¹` form). -/
theorem norm_fourierCoeff_real460 {h : G → ℝ} (χ : AddChar G ℂ) :
    ‖fourierCoeff (fun x => ((h x : ℝ) : ℂ)) χ‖ ≤
      (∑ x : G, |h x|) / (Fintype.card G : ℝ) := by
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  unfold fourierCoeff
  rw [norm_mul]
  have hinv : ‖((Fintype.card G : ℂ))⁻¹‖ = ((Fintype.card G : ℝ))⁻¹ := by
    simp
  rw [hinv, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
  calc ‖∑ x : G, ((h x : ℝ) : ℂ) * (starRingEnd ℂ) (χ x)‖
      ≤ ∑ x : G, ‖((h x : ℝ) : ℂ) * (starRingEnd ℂ) (χ x)‖ :=
        norm_sum_le _ _
    _ = ∑ x : G, |h x| := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [Complex.norm_real, Real.norm_eq_abs, AddChar.norm_apply]

/-- Positive-part function `(1-g)_+` as a complex function. -/
noncomputable def posPartFun460 (g : G → ℝ) : G → ℂ :=
  fun x => ((posPart460 (1 - g x) : ℝ) : ℂ)

/-- Negative-part function `(g-1)_+` as a complex function. -/
noncomputable def negPartFun460 (g : G → ℝ) : G → ℂ :=
  fun x => ((posPart460 (g x - 1) : ℝ) : ℂ)

theorem posPartFun460_eq {g : G → ℝ} :
    posPartFun460 g =
      (fun _ : G => (1 : ℂ)) - (fun x => ((g x : ℝ) : ℂ)) + negPartFun460 g := by
  funext x
  have h := posPart460_sub_eq (g x)
  simp only [posPartFun460, negPartFun460, Pi.add_apply, Pi.sub_apply]
  rw [h]
  push_cast
  ring

/-- **Decomposition bound for `(1-g)_+` itself:**
`‖(1-g)_+^ χ‖ ≤ [χ=0] + ‖ĝχ‖ + (∑(g-1)_+)/|G|`.
This bounds the coefficient of `(1-g)_+`, **not** of `1_T`
(see `not_sharp_transfer460`). -/
theorem norm_fourierCoeff_posPart460_le {g : G → ℝ} (χ : AddChar G ℂ) :
    ‖fourierCoeff (posPartFun460 g) χ‖ ≤
      (if χ = 0 then 1 else 0) +
        ‖fourierCoeff (fun x => ((g x : ℝ) : ℂ)) χ‖ +
        (∑ x : G, posPart460 (g x - 1)) / (Fintype.card G : ℝ) := by
  have hneg : ‖fourierCoeff (negPartFun460 g) χ‖ ≤
      (∑ x : G, posPart460 (g x - 1)) / (Fintype.card G : ℝ) := by
    have h := norm_fourierCoeff_real460 (h := fun x => posPart460 (g x - 1)) χ
    have heq : (∑ x : G, |posPart460 (g x - 1)|) =
        ∑ x : G, posPart460 (g x - 1) :=
      Finset.sum_congr rfl fun x _ => abs_of_nonneg (posPart460_nonneg _)
    rw [heq] at h
    exact h
  calc ‖fourierCoeff (posPartFun460 g) χ‖
      = ‖fourierCoeff (fun _ : G => (1 : ℂ)) χ -
          fourierCoeff (fun x => ((g x : ℝ) : ℂ)) χ +
          fourierCoeff (negPartFun460 g) χ‖ := by
        rw [posPartFun460_eq, fourierCoeff_add460, fourierCoeff_sub460]
    _ ≤ ‖fourierCoeff (fun _ : G => (1 : ℂ)) χ -
          fourierCoeff (fun x => ((g x : ℝ) : ℂ)) χ‖ +
          ‖fourierCoeff (negPartFun460 g) χ‖ := norm_add_le _ _
    _ ≤ (‖fourierCoeff (fun _ : G => (1 : ℂ)) χ‖ +
          ‖fourierCoeff (fun x => ((g x : ℝ) : ℂ)) χ‖) +
          ‖fourierCoeff (negPartFun460 g) χ‖ :=
        add_le_add_left (norm_sub_le _ _) _
    _ ≤ (if χ = 0 then 1 else 0) +
          ‖fourierCoeff (fun x => ((g x : ℝ) : ℂ)) χ‖ +
          (∑ x : G, posPart460 (g x - 1)) / (Fintype.card G : ℝ) := by
        rw [fourierCoeff_one460]
        have h1 : ‖(if χ = 0 then (1 : ℂ) else 0)‖ =
            (if χ = 0 then (1 : ℝ) else 0) := by
          by_cases hχ : χ = 0 <;> simp [hχ]
        rw [h1]
        have hnn1 : (0 : ℝ) ≤ (if χ = 0 then (1 : ℝ) else 0) := by
          by_cases hχ : χ = 0 <;> simp [hχ]
        have hnn2 : (0 : ℝ) ≤
            (∑ x : G, posPart460 (g x - 1)) / (Fintype.card G : ℝ) :=
          div_nonneg (Finset.sum_nonneg fun x _ => posPart460_nonneg _)
            (Nat.cast_nonneg _)
        linarith [hneg, hnn1, hnn2]

/-- With the convolution identity, for `χ≠0`:
`‖(1-g)_+^ χ‖ ≤ α_B·(‖rel_Wχ‖·‖rel_{X'}χ‖ + 1)`, `α_B=|B|/|G|`.
(For `(1-g)_+`, not for `rel_T`.) -/
theorem norm_fourierCoeff_posPart_rowMean460_le {B W X' : Finset G}
    (hB : B.Nonempty) (hW : W.Nonempty) (hX' : X'.Nonempty)
    {χ : AddChar G ℂ} (hχ : χ ≠ 0) :
    ‖fourierCoeff (posPartFun460 (rowMean460 B W X')) χ‖ ≤
      ((B.card : ℝ) / (Fintype.card G : ℝ)) *
        (‖relCoeff264 W χ‖ * ‖relCoeff264 X' χ‖ + 1) := by
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hdecomp := norm_fourierCoeff_posPart460_le
    (g := rowMean460 B W X') χ
  rw [if_neg hχ, zero_add] at hdecomp
  have hghat : ‖fourierCoeff (fun x => ((rowMean460 B W X' x : ℝ) : ℂ)) χ‖ =
      ((B.card : ℝ) / (Fintype.card G : ℝ)) *
        (‖relCoeff264 W χ‖ * ‖relCoeff264 X' χ‖) := by
    have h := fourierCoeff_rowMean460 hB hW hX' χ
    have hfun : (fun x => ((rowMean460 B W X' x : ℝ) : ℂ)) =
        rowMeanFun460 B W X' := rfl
    rw [hfun, h]
    simp [norm_mul, Complex.norm_conj, div_mul_eq_mul_div]
    exact mul_assoc _ _ _
  have hnegpart : (∑ x : G, posPart460 (rowMean460 B W X' x - 1)) /
        (Fintype.card G : ℝ) ≤
      (B.card : ℝ) / (Fintype.card G : ℝ) := by
    have hsumle : (∑ x : G, posPart460 (rowMean460 B W X' x - 1)) ≤
        (B.card : ℝ) := by
      rw [← sum_rowMean460 hB hW hX']
      refine Finset.sum_le_sum fun x _ => ?_
      have hg := rowMean460_nonneg (B := B) (W := W) (X' := X') x
      exact max_le (by linarith) hg
    exact div_le_div_of_nonneg_right hsumle hNpos.le
  calc ‖fourierCoeff (posPartFun460 (rowMean460 B W X')) χ‖
      ≤ ‖fourierCoeff (fun x => ((rowMean460 B W X' x : ℝ) : ℂ)) χ‖ +
          (∑ x : G, posPart460 (rowMean460 B W X' x - 1)) /
            (Fintype.card G : ℝ) := hdecomp
    _ ≤ ((B.card : ℝ) / (Fintype.card G : ℝ)) *
          (‖relCoeff264 W χ‖ * ‖relCoeff264 X' χ‖) +
          ((B.card : ℝ) / (Fintype.card G : ℝ)) := by
        rw [hghat]
        linarith [hnegpart]
    _ = ((B.card : ℝ) / (Fintype.card G : ℝ)) *
          (‖relCoeff264 W χ‖ * ‖relCoeff264 X' χ‖ + 1) := by ring

/-! ## §4. `InSum460` (verbatim `inSum_norm_le455` RHS) and τE extraction -/

/-- **`InSum460`:** the `inSum_norm_le455` bound at level `s`, verbatim
RHS (`η = 2·2^{-s}` form): `‖inSum448‖ ≤ (2·((2:ℝ)^s)⁻¹)·(|G|/√(|T||X'|))`. -/
noncomputable def InSum460 {r : ℕ} (γ : Fin r → AddChar G ℂ)
    (W X' T : Finset G) (s : ℕ) : Prop :=
  ‖inSum448 γ W X' T‖ ≤
    (2 * (((2 : ℝ) ^ s)⁻¹)) *
      ((Fintype.card G : ℝ) / Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)))

/-- `InSum460` from `SamplerDefect455` at level `s` (verbatim
`inSum_norm_le455`, Sub456). -/
theorem inSum460_of_sampler455 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    {W X' T : Finset G} (hX' : X'.Nonempty) (hT : T.Nonempty)
    {K : ℝ} (hSamp : SamplerDefect455 γ ρ W X' T K) (s : ℕ) :
    InSum460 γ W X' T s :=
  inSum_norm_le455 hX' hT hSamp s

/-- Conjunct (b) of `SamplerDefect455` verbatim (plain `H`-translate
`L¹` defects for `1_T,1_{X'},1_W`, `H=coordKerSubgroup γ`, level
`2^{-s}`); extracted for reference — `inSum_norm_le455` uses (c)+(d). -/
theorem sampler_plain460 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    {W X' T : Finset G} {K : ℝ}
    (hSamp : SamplerDefect455 γ ρ W X' T K) (s : ℕ) :
    (∀ h ∈ coordKerSubgroup γ,
      lpAvgPow267 (fun x => ind442 T (x + h) - ind442 T x) 1 ≤
        (((2 : ℝ) ^ s)⁻¹) * ((T.card : ℝ) / (Fintype.card G : ℝ))) ∧
    (∀ h ∈ coordKerSubgroup γ,
      lpAvgPow267 (fun x => ind442 X' (x + h) - ind442 X' x) 1 ≤
        (((2 : ℝ) ^ s)⁻¹) * ((X'.card : ℝ) / (Fintype.card G : ℝ))) ∧
    (∀ h ∈ coordKerSubgroup γ,
      lpAvgPow267 (fun x => ind442 W (x + h) - ind442 W x) 1 ≤
        (((2 : ℝ) ^ s)⁻¹) * ((W.card : ℝ) / (Fintype.card G : ℝ))) := by
  obtain ⟨_, _, _, hT, hX', hW, _, _⟩ := hSamp s
  exact ⟨hT, hX', hW⟩

/-- **τE extraction (`tauE460`), exact constants.**
Assume scaled deviation `epss ≤ |D̃-1|` for
`D̃ = scaledDisc455 B W X' T`, `B=Bohr(Γ,ρ)`, and the in-span bound
`‖inSum448‖ ≤ epss/2` (`InSum460` at a suitable `s`, §4 corollary).
Then there is `χ∉spanΓ`, active, and `τE=min‖rel_Wχ‖(1/4)` with
`min(epss²·α_X'·δB·α_B²/4, 1/16) ≤ τE²`, `α_B=|B|/|G|`,
`α_X'≤|X'|/|B|`, `δB≤|T|/|B|`.  Constant `c460=1/4`.
Proof: `outSum_ge_half_of_scaled455` (half the scaled deviation is
out-of-span), spectrum mass `sum_norm_mul_norm_fourier_le`
(`scalar_exists_of_mass442` + `mul_bound_of_mass442`, Sub446 §5-6),
density substitution.  No layer-cake input is needed for this
extraction — §3 shows layer-cake does not improve it as sketched. -/
theorem tauE460 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ)
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    {αX δB epss : ℝ} (hα : 0 < αX) (hδ : 0 < δB) (heps : 0 < epss)
    (hX'dens : αX ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDevS : epss ≤
      |scaledDisc455 (bohrSet (Finset.univ.image γ) ρ) W X' T - 1|)
    (hIn : ‖inSum448 γ W X' T‖ ≤ epss / 2) :
    ∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      χ ∉ spanChars268 γ ∧ (∃ y ∈ coordKer γ, χ y ≠ 1) ∧
      0 < τE ∧ τE ≤ 1 / 4 ∧ τE ≤ ‖relCoeff264 W χ‖ ∧
      min (epss ^ 2 * αX * δB *
        (((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
          (Fintype.card G : ℝ)) ^ 2 / 4) (1 / 16) ≤ τE ^ 2 := by
  classical
  set B := bohrSet (Finset.univ.image γ) ρ with hBdef
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hTpos : (0 : ℝ) < (T.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hT
  have hX'pos : (0 : ℝ) < (X'.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hX'
  have houtge : epss / 2 ≤ ‖outSum448 γ W X' T‖ :=
    outSum_ge_half_of_scaled455 hBne hW hX' hT hDevS hIn
  have hOut : ((Fintype.card G : ℝ) / (B.card : ℝ)) *
        ((epss / 2) * ((B.card : ℝ) / (Fintype.card G : ℝ))) ≤
      ‖∑ χ ∈ Finset.univ.filter
          (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        (starRingEnd ℂ) (relCoeff264 T χ * relCoeff264 X' χ) *
          relCoeff264 W χ‖ := by
    have heq : ((Fintype.card G : ℝ) / (B.card : ℝ)) *
        ((epss / 2) * ((B.card : ℝ) / (Fintype.card G : ℝ))) = epss / 2 := by
      field_simp [hBpos.ne', hNpos.ne']
    rw [heq, ← outSum448_eq_filter]
    exact houtge
  have hMass : (∑ χ ∈ Finset.univ.filter
        (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ),
        ‖relCoeff264 T χ‖ * ‖relCoeff264 X' χ‖) ≤
      (Fintype.card G : ℝ) / Real.sqrt ((T.card : ℝ) * (X'.card : ℝ)) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) ?_) ?_
    · intro χ _ _
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · exact sum_norm_mul_norm_fourier_le hT hX'
  have hLnn : (0 : ℝ) ≤ ((Fintype.card G : ℝ) / (B.card : ℝ)) *
      ((epss / 2) * ((B.card : ℝ) / (Fintype.card G : ℝ))) :=
    mul_nonneg (div_nonneg hNpos.le hBpos.le)
      (mul_nonneg (by linarith [heps.le]) (div_nonneg hBpos.le hNpos.le))
  obtain ⟨χ, hχs, hχbound⟩ := scalar_exists_of_mass442 hsout hLnn hOut hMass
  have hχout : χ ∉ spanChars268 γ := (Finset.mem_filter.mp hχs).2
  have hmul := mul_bound_of_mass442 hNpos hBpos hTpos hX'pos hχbound
  have hact : ∃ y ∈ coordKer γ, χ y ≠ 1 := by
    by_contra hcon
    push_neg at hcon
    exact hχout (mem_spanChars268.mpr hcon)
  have hαB : αX * (B.card : ℝ) ≤ (X'.card : ℝ) :=
    (le_div_iff₀ hBpos).mp hX'dens
  have hδB' : δB * (B.card : ℝ) ≤ (T.card : ℝ) :=
    (le_div_iff₀ hBpos).mp hδdens
  have hprod : (αX * (B.card : ℝ)) * (δB * (B.card : ℝ)) ≤
      (X'.card : ℝ) * (T.card : ℝ) :=
    mul_le_mul hαB hδB' (mul_nonneg hδ.le hBpos.le) hX'pos.le
  set Δ : ℝ := (epss / 2) * ((B.card : ℝ) / (Fintype.card G : ℝ)) with hΔdef
  have hprodΔ : (Δ ^ 2 * αX * δB) * (B.card : ℝ) ^ 2 ≤
      Δ ^ 2 * ((T.card : ℝ) * (X'.card : ℝ)) := by
    calc (Δ ^ 2 * αX * δB) * (B.card : ℝ) ^ 2
        = Δ ^ 2 * ((αX * (B.card : ℝ)) * (δB * (B.card : ℝ))) := by ring
      _ ≤ Δ ^ 2 * ((X'.card : ℝ) * (T.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod (sq_nonneg Δ)
      _ = Δ ^ 2 * ((T.card : ℝ) * (X'.card : ℝ)) := by ring
  have hrelbound : Δ ^ 2 * αX * δB ≤ ‖relCoeff264 W χ‖ ^ 2 := by
    have hle : (Δ ^ 2 * αX * δB) * (B.card : ℝ) ^ 2 ≤
        ‖relCoeff264 W χ‖ ^ 2 * (B.card : ℝ) ^ 2 := by
      refine le_trans hprodΔ ?_
      calc Δ ^ 2 * ((T.card : ℝ) * (X'.card : ℝ))
          ≤ (B.card : ℝ) ^ 2 * ‖relCoeff264 W χ‖ ^ 2 := hmul
        _ = ‖relCoeff264 W χ‖ ^ 2 * (B.card : ℝ) ^ 2 := by ring
    exact (mul_le_mul_iff_left₀ (pow_pos hBpos 2)).mp hle
  have heqΔ : Δ ^ 2 * αX * δB =
      epss ^ 2 * αX * δB *
        (((B.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) / 4 := by
    rw [hΔdef]; ring
  have hpos2 : (0 : ℝ) < Δ ^ 2 * αX * δB := by
    have hΔpos : 0 < Δ :=
      mul_pos (by linarith [heps]) (div_pos hBpos hNpos)
    exact mul_pos (mul_pos (pow_pos hΔpos 2) hα) hδ
  have hrelpos : 0 < ‖relCoeff264 W χ‖ := by
    by_contra hc
    push_neg at hc
    have hz : ‖relCoeff264 W χ‖ = 0 := le_antisymm hc (norm_nonneg _)
    rw [hz] at hrelbound
    simp at hrelbound
    linarith
  refine ⟨χ, min ‖relCoeff264 W χ‖ (1 / 4), hχout, hact,
    lt_min hrelpos (by norm_num), min_le_right _ _, min_le_left _ _, ?_⟩
  rcases le_total ‖relCoeff264 W χ‖ (1 / 4 : ℝ) with hle | hle
  · rw [min_eq_left hle]
    refine le_trans (min_le_left _ _) ?_
    rw [← heqΔ]
    exact hrelbound
  · rw [min_eq_right hle]
    calc min (epss ^ 2 * αX * δB *
          (((B.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) / 4) (1 / 16 : ℝ)
        ≤ 1 / 16 := min_le_right _ _
      _ = (1 / 4 : ℝ) ^ 2 := by norm_num

/-- `tauE460` with `InSum460` supplied by `SamplerDefect455` at level
`s` and the level condition `(2·2^{-s})·M ≤ epss/2`,
`M = |G|/√(|T||X'|)` (the `inSum_norm_le455` `η`-form). -/
theorem tauE460_of_sampler460 {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ)
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty) {K : ℝ}
    (hSamp : SamplerDefect455 γ ρ W X' T K)
    {αX δB epss : ℝ} (hα : 0 < αX) (hδ : 0 < δB) (heps : 0 < epss)
    (hX'dens : αX ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDevS : epss ≤
      |scaledDisc455 (bohrSet (Finset.univ.image γ) ρ) W X' T - 1|)
    (s : ℕ)
    (hlevel : (2 * (((2 : ℝ) ^ s)⁻¹)) *
        ((Fintype.card G : ℝ) /
          Real.sqrt ((T.card : ℝ) * (X'.card : ℝ))) ≤ epss / 2) :
    ∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      χ ∉ spanChars268 γ ∧ (∃ y ∈ coordKer γ, χ y ≠ 1) ∧
      0 < τE ∧ τE ≤ 1 / 4 ∧ τE ≤ ‖relCoeff264 W χ‖ ∧
      min (epss ^ 2 * αX * δB *
        (((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
          (Fintype.card G : ℝ)) ^ 2 / 4) (1 / 16) ≤ τE ^ 2 :=
  tauE460 hρ0 hW hX' hT hα hδ heps hX'dens hδdens hsout hDevS
    (le_trans (inSum460_of_sampler455 hX' hT hSamp s) hlevel)

/-- Unscaled form: unscaled deviation `εu ≤ |D-α_B|` and
`‖inSum‖ ≤ (|G|/|B|)(εu/2)` give
`min(εu²·α_X'·δB/4, 1/16) ≤ τE²` (`c460=1/4`; Sub446
`cor442_proved` shape without the common-`α` hypothesis on `W`). -/
theorem tauE460_unscaled {r : ℕ} {γ : Fin r → AddChar G ℂ} {ρ : ℝ}
    (hρ0 : 0 < ρ)
    {W X' T : Finset G} (hW : W.Nonempty) (hX' : X'.Nonempty)
    (hT : T.Nonempty)
    {αX δB εu : ℝ} (hα : 0 < αX) (hδ : 0 < δB) (hε : 0 < εu)
    (hX'dens : αX ≤ (X'.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hδdens : δB ≤ (T.card : ℝ) /
      ((bohrSet (Finset.univ.image γ) ρ).card : ℝ))
    (hsout : (Finset.univ.filter
      (fun χ : AddChar G ℂ => χ ∉ spanChars268 γ)).Nonempty)
    (hDevU : εu ≤
      |discNorm442 (bohrSet (Finset.univ.image γ) ρ) W X' T -
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ) /
          (Fintype.card G : ℝ)|)
    (hIn : ‖inSum448 γ W X' T‖ ≤
      ((Fintype.card G : ℝ) /
        ((bohrSet (Finset.univ.image γ) ρ).card : ℝ)) * (εu / 2)) :
    ∃ χ : AddChar G ℂ, ∃ τE : ℝ,
      χ ∉ spanChars268 γ ∧ (∃ y ∈ coordKer γ, χ y ≠ 1) ∧
      0 < τE ∧ τE ≤ 1 / 4 ∧ τE ≤ ‖relCoeff264 W χ‖ ∧
      min (εu ^ 2 * αX * δB / 4) (1 / 16) ≤ τE ^ 2 := by
  classical
  set B := bohrSet (Finset.univ.image γ) ρ with hBdef
  have hBne : B.Nonempty := ⟨0, zero_mem_bohrSet hρ0.le⟩
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hBne
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hepss : (0 : ℝ) < ((Fintype.card G : ℝ) / (B.card : ℝ)) * εu :=
    mul_pos (div_pos hNpos hBpos) hε
  have hDevS : ((Fintype.card G : ℝ) / (B.card : ℝ)) * εu ≤
      |scaledDisc455 B W X' T - 1| := by
    rw [abs_scaledDisc455_sub_one455 hBne]
    exact mul_le_mul_of_nonneg_left hDevU (div_nonneg hNpos.le hBpos.le)
  have hIn' : ‖inSum448 γ W X' T‖ ≤
      (((Fintype.card G : ℝ) / (B.card : ℝ)) * εu) / 2 := by
    have heq : (((Fintype.card G : ℝ) / (B.card : ℝ)) * εu) / 2 =
        ((Fintype.card G : ℝ) / (B.card : ℝ)) * (εu / 2) := by ring
    rwa [heq]
  obtain ⟨χ, τE, hχout, hact, hτpos, hτ14, hτle, hbound⟩ :=
    tauE460 hρ0 hW hX' hT hα hδ hepss hX'dens hδdens hsout hDevS hIn'
  refine ⟨χ, τE, hχout, hact, hτpos, hτ14, hτle, ?_⟩
  have hexpr : (((Fintype.card G : ℝ) / (B.card : ℝ)) * εu) ^ 2 *
        αX * δB * (((B.card : ℝ) / (Fintype.card G : ℝ)) ^ 2) / 4 =
      εu ^ 2 * αX * δB / 4 := by
    field_simp [hBpos.ne', hNpos.ne']
  rwa [hexpr] at hbound

/-! ## §5. Trim ⇒ scaled deviation: the extra hypothesis needed -/

/-- Trim (`discNorm442 ≤ 1-eps`, unscaled) gives scaled deviation
`epss` **only under** the extra scale condition
`(|G|/|B|)(1-eps) ≤ 1-epss` (i.e. `epss ≤ 1-(1-eps)/α_B`, forcing
`α_B` close to `1` when `eps,epss>0`).  Without it trim gives no
scaled deviation (`D=α_B` has deviation `0`). -/
theorem scaledDev460_of_trim460 {B W X' T : Finset G} {eps epss : ℝ}
    (hB : B.Nonempty)
    (htrim : discNorm442 B W X' T ≤ 1 - eps)
    (hscale : ((Fintype.card G : ℝ) / (B.card : ℝ)) * (1 - eps) ≤
      1 - epss) :
    epss ≤ |scaledDisc455 B W X' T - 1| := by
  have hBpos : (0 : ℝ) < (B.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr hB
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have hle : scaledDisc455 B W X' T ≤ 1 - epss := by
    refine le_trans ?_ hscale
    unfold scaledDisc455
    exact mul_le_mul_of_nonneg_left htrim (div_nonneg hNpos.le hBpos.le)
  exact scaledDev_of_scaledTrim455 hle

/-! ## §6. Counterexamples: sharp transfer and doubling -/

/-- Bad row-mean profile on `ZMod 2` for the sharp-transfer test. -/
noncomputable def gBad460 : ZMod 2 → ℝ :=
  fun x => if x = 0 then 1 / 2 else 3 / 4

theorem gBad460_zero : gBad460 0 = 1 / 2 := by
  unfold gBad460
  exact if_pos rfl

theorem gBad460_one : gBad460 1 = 3 / 4 := by
  unfold gBad460
  exact if_neg (by decide)

theorem layer_gBad460 (x : ZMod 2) :
    indReal460 ({0} : Finset (ZMod 2)) x ≤
      posPart460 (1 - gBad460 x) / (1 / 2) := by
  rcases zmod2_cases455 x with rfl | rfl
  · have h1 : indReal460 ({0} : Finset (ZMod 2)) 0 = 1 :=
      indReal460_of_mem (Finset.mem_singleton_self 0)
    rw [h1]
    norm_num [posPart460, gBad460_zero]
  · have h0 : indReal460 ({0} : Finset (ZMod 2)) 1 = 0 :=
      indReal460_of_notMem (by decide)
    rw [h0]
    exact div_nonneg (posPart460_nonneg _) (by norm_num)

theorem norm_rel_gBad460 :
    ‖relCoeff264 ({0} : Finset (ZMod 2)) psi455‖ = 1 := by
  rw [relCoeff264_apply442 (χ := psi455) ⟨0, Finset.mem_singleton_self 0⟩]
  simp [psi455_zero455]

theorem fourier_posPart_gBad460 :
    fourierCoeff
      (fun x => ((posPart460 (1 - gBad460 x) / (1 / 2) : ℝ) : ℂ)) psi455 =
      1 / 4 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  unfold fourierCoeff
  rw [huniv, Finset.sum_pair (show (0 : ZMod 2) ≠ 1 by decide)]
  norm_num [posPart460, gBad460_zero, gBad460_one, psi455_zero455,
    psi455_one455, ZMod.card]

/-- **Sharp layer-cake→Fourier transfer is false in general:**
`g=(1/2,3/4)`, `eps=1/2`, `T={0}` on `ZMod 2` satisfies layer-cake
(`layer_gBad460`) and `‖rel_T χ‖=1` for the nontrivial `χ`, but
`(|G|/|T|)·‖((1-g)_+/eps)^ χ‖ = 1/2 < 1`.  Pointwise domination does
not dominate Fourier coefficients. -/
theorem not_sharp_transfer460 :
    ¬ ‖relCoeff264 ({0} : Finset (ZMod 2)) psi455‖ ≤
      ((Fintype.card (ZMod 2) : ℝ) / (({0} : Finset (ZMod 2)).card : ℝ)) *
        ‖fourierCoeff
          (fun x => ((posPart460 (1 - gBad460 x) / (1 / 2) : ℝ) : ℂ))
          psi455‖ := by
  rw [norm_rel_gBad460, fourier_posPart_gBad460]
  norm_num [ZMod.card]

/-- **Doubling does not preserve out-of-span in general:**
on `ZMod 2` with `γ≡0`, the nontrivial character is out-of-span
while its double is `0`, in-span.  (Doubling invariance needs `2`
invertible on the dual, e.g. odd `ZMod N` as in Sub215.) -/
theorem double_mem_span460 :
    psi455 + psi455 ∈
        spanChars268 (fun _ : Fin 1 => (0 : AddChar (ZMod 2) ℂ)) ∧
      psi455 ∉
        spanChars268 (fun _ : Fin 1 => (0 : AddChar (ZMod 2) ℂ)) := by
  constructor
  · rw [mem_spanChars268]
    intro y _
    rcases zmod2_cases455 y with rfl | rfl
    · simp [AddChar.add_apply, psi455_zero455]
    · simp [AddChar.add_apply, psi455_one455]
  · intro h
    have hmem1 : (1 : ZMod 2) ∈
        coordKer (fun _ : Fin 1 => (0 : AddChar (ZMod 2) ℂ)) := by
      rw [mem_coordKer]
      intro i
      simp
    have h1 := (mem_spanChars268.mp h) 1 hmem1
    rw [psi455_one455] at h1
    norm_num at h1

end Erdos787Analytic.Sub463LayerCake

#print axioms Erdos787Analytic.Sub463LayerCake.layercake460
#print axioms Erdos787Analytic.Sub463LayerCake.fourierCoeff_rowMean460
#print axioms Erdos787Analytic.Sub463LayerCake.norm_relCoeff_le_L1_460
#print axioms Erdos787Analytic.Sub463LayerCake.norm_fourierCoeff_posPart460_le
#print axioms Erdos787Analytic.Sub463LayerCake.tauE460
#print axioms Erdos787Analytic.Sub463LayerCake.tauE460_unscaled
#print axioms Erdos787Analytic.Sub463LayerCake.scaledDev460_of_trim460
#print axioms Erdos787Analytic.Sub463LayerCake.not_sharp_transfer460
#print axioms Erdos787Analytic.Sub463LayerCake.double_mem_span460
